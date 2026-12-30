"""plasTeX side of the blueprint of the SRG_Aut repository (the PDF side is in the preamble of the .tex file).

Loads the Lean blueprint package with the dependency graph, and then
  * keeps in the graph only the statements which carry a \\lean{...} link and which the main theorems use;
  * draws one framed region per project, side by side, and above them the region Common;
  * points every Lean link to the source line in the repository (lean_links.json, written by lean_index.py);
  * draws the certificates (statements checked outside Lean by a verified checker) as octagons;
  * counts a linked statement with \\leanok as proved in Lean, whether or not a proof environment follows it;
  * gives every theorem which is proved in Lean the same green, whether or not certificates are among its hypotheses;
  * draws the two main theorems (environment maintheorem) as pale lavender double circles.
"""
import json
from pathlib import Path

from plasTeX.Logging import getLogger
from plasTeX.PackageResource import PackageTemplateDir
from plastexdepgraph.Packages.depgraph import DepGraph, item_kind

log = getLogger()

MAIN_COLOR = '#E4DAF2'        # the two main theorems: a pale lavender

LEGEND = [
    ('Boxes', 'definitions'),
    ('Ellipses', 'theorems, lemmas and facts'),
    ('Double circles, lavender', 'the two main theorems'),
    ('Octagons', 'certificates: formulas which Lean prints and whose unsatisfiability is checked outside Lean by a verified checker'),
    ('Green ellipses', 'proved in Lean; the certificates from which a path of arrows leads to them, if any, are hypotheses'),
    ('Dashed arrow', 'used in the statement'),
    ('Solid arrow', 'used in the proof'),
]


# one framed region of the graph per project, side by side, and above them the region Common for what they share
REGIONS = [('srg69', 'srg(69,20,7,5)'), ('srg88', 'srg(88,27,6,9), orders 5 and 11')]
_to_dot = DepGraph.to_dot


def _reduce(graph):
    """transitive reduction of the arrows (as the graph package does with graphviz's tred, which is switched off
    here so that the invisible layout arrows below cannot remove a real one)"""
    succ = {}
    for u, v in graph.edges():
        succ.setdefault(u, set()).add(v)
    def reach(u):
        seen, todo = set(), list(succ.get(u, ()))
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(succ.get(x, ()))
        return seen
    far = {u: set().union(*(reach(w) for w in succ[u])) for u in succ}
    for u, v in list(graph.edges()):
        if v in far.get(u, set()):
            graph.delete_edge(u, v)


def to_dot_with_regions(self, shapes):
    graph = _to_dot(self, shapes)
    _reduce(graph)
    names = [n.get_name() for n in graph.nodes()]
    def region(name):
        tail = name.split(':')[-1]
        return next((key for key, _ in REGIONS if tail.startswith(key)), 'common')
    style = dict(style='rounded', color='#B8B8B8', fontcolor='#555555')
    invisible = dict(shape='point', style='invis', width=0, height=0, label='')
    common = [n for n in names if region(n) == 'common']
    graph.add_subgraph(common, name='cluster_common', label='Common', **style)
    # layout only (invisible): an anchor above each project region, both on one level in the order of REGIONS
    # and below every node of Common; every statement of a project below its anchor. For this, arrows from the anchor
    # to the statements which no other one of the region leads to are enough, and each arrow takes up space. The
    # anchors are not in the regions, since Graphviz keeps the given order of nodes on one level only if they do not
    # lie in two regions
    graph.graph_attr['newrank'] = 'true'
    graph.add_node('layout_floor', **invisible)
    for n in common:
        graph.add_edge(n, 'layout_floor', style='invis')
    anchors = []
    for key, label in REGIONS:
        members = [n for n in names if region(n) == key]
        if not members:
            continue
        anchor = 'layout_' + key
        graph.add_node(anchor, **invisible)
        graph.add_edge('layout_floor', anchor, style='invis')
        below = {v for u, v in graph.edges() if region(u) == key}
        for n in members:
            if n not in below:
                graph.add_edge(anchor, n, style='invis', weight=0)
        graph.add_subgraph(members, name='cluster_' + key, label=label, **style)
        anchors.append(anchor)
    graph.add_subgraph(anchors, name='layout_anchors', rank='same')
    for a, b in zip(anchors, anchors[1:]):
        graph.add_edge(a, b, style='invis')
    return graph


DepGraph.to_dot = to_dot_with_regions


def ProcessOptions(options, document):
    opts = dict(options)
    opts.setdefault('dep_graph', True)
    opts.setdefault('nonreducedgraph', True)       # the reduction is done in to_dot_with_regions
    opts.setdefault('thms', 'definition+lemma+proposition+theorem+maintheorem+corollary+fact+certificate')
    document.context.loadPythonPackage(document, 'blueprint', opts)
    shapes = document.userdata['dep_graph'].setdefault('shapes', {'definition': 'box'})
    shapes['certificate'] = 'octagon'
    shapes['maintheorem'] = 'doublecircle'
    document.addPackageResource(PackageTemplateDir(path=Path(__file__).parent / 'renderer_templates'))

    def graphs():
        return document.userdata['dep_graph']['graphs'].values()

    def prune():
        for graph in graphs():
            linked = {n for n in graph.nodes if n.userdata.get('leandecls')}
            arrows = {(s, t) for (s, t) in graph.edges | graph.proof_edges if s in linked and t in linked}
            # what the main theorems use: the main theorems and everything from which an arrow leads to them
            keep = {n for n in linked if item_kind(n) == 'maintheorem'}
            grew = True
            while grew:
                new = {s for (s, t) in arrows if t in keep} - keep
                keep |= new
                grew = bool(new)
            dropped = len(graph.nodes) - len(keep)
            graph.nodes = keep
            graph.edges = {(s, t) for (s, t) in graph.edges if s in keep and t in keep}
            graph.proof_edges = {(s, t) for (s, t) in graph.proof_edges if s in keep and t in keep}
            log.info(f'dependency graph: {len(keep)} statements which the main theorems use, {dropped} left out '
                     f'({len(linked) - len(keep)} of them with a Lean link)')

    document.addPostParseCallbacks(120, prune)      # after the graph is made (110), before the Lean data (150)

    def finish():
        path = Path(document.userdata.get('working-dir', '.')) / 'lean_links.json'
        links = json.loads(path.read_text()) if path.exists() else {}
        for graph in graphs():
            for node in graph.nodes:
                data = node.userdata
                data['lean_urls'] = [(d, links.get(d) or u) for d, u in data.get('lean_urls', [])]
                kind = item_kind(node)
                if kind == 'certificate':
                    data['proved'] = False
                elif kind != 'definition' and data.get('leanok'):
                    data['proved'] = True
                data['fully_proved'] = data.get('proved', False)      # one green for every proved theorem
        document.userdata['dep_graph']['legend'] = LEGEND
        fill = document.userdata['dep_graph']['fillcolorizer']
        document.userdata['dep_graph']['fillcolorizer'] = (
            lambda node: MAIN_COLOR if item_kind(node) == 'maintheorem' else fill(node))

    document.addPostParseCallbacks(160, finish)     # after the Lean data and the legend of the blueprint package
