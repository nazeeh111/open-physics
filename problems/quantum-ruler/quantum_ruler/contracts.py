"""One entry point for the command line and the independent source replay."""
from .counts import count_report
from . import column, interval, mode, plateau, revival, phase_pair, shapes
from .pair_map import report as map_report
from .scan import report as scan_report
from .cut import report as cut_report
from .hot_legs import hot_report
from .pair_heat import pair_report
from .pair_change import change_report,tensor_report
from .entropy_paths import entropy_report
from .levels import levels_report
from .vanadate import chain_report,audit_report
from .copper_series import series_report
from .field_filter import filter_report
from .cover import cover_report
from .valence import transfer_report
from .routing import routing_report
from .order import order_report
from .order_counts import count_report as order_count_report
from .blind import blind_report
from .isotope import isotope_report
from .gradient import challenge_report
from .echo import echo_report
from .moments import moment_report
from .parity import parity_report
from .quartet import bridge_report
from .spectra import analyze, verify, require_report
from .sweep import sweep_report
from .tags import tag_report
from .window_probe import window_report

_REPORTERS={
    "qr-interval/1":interval.report,
    "qr-mode/1":mode.report,
    "qr-plateau/1":plateau.report,
    "qr-shapes/1":shapes.report,
    "qr-blocks/1":column.report,
    "qr-axis/1":column.report,
    "qr-revival/1":revival.report,
    "qr-phase-pair/1":phase_pair.report,
    "qr-scan/1":scan_report,
    "qr-cut/1":cut_report,
    "qr-pair-map/1":map_report,
    "qr-hot-legs/1":hot_report,
    "qr-pair-heat/1":pair_report,
    "qr-pair-change/1":change_report,
    "qr-tensor/1":tensor_report,
    "qr-entropy/1":entropy_report,
    "qr-levels/1":levels_report,
    "qr-chain/1":chain_report,
    "qr-heat-audit/1":audit_report,
    "qr-series/1":series_report,
    "qr-field-filter/1":filter_report,
    "qr-cover/1":cover_report,
    "qr-transfer/1":transfer_report,
    "qr-routing/1":routing_report,
    "qr-order/1":order_report,
    "qr-order-counts/1":order_count_report,
    "qr-blind/1":blind_report,
    "qr-isotope/1":isotope_report,
    "qr-challenge/1":challenge_report,
    "qr-bridge/1":bridge_report,
    "qr-sweep/1":sweep_report,
    "qr-echo/1":echo_report,
    "qr-tags/1":tag_report,
    "qr-window/1":window_report,
    "qr-moment/1":moment_report,
    "qr-parity/1":parity_report,
    "qr-comb/1":parity_report,
    "qr-counts/1":count_report,
}


def analyze_input(data):
    return _REPORTERS.get(data["schema"],analyze)(data)


def verify_input(data,report):
    require_report(report)
    _REPORTERS.get(data["schema"],verify)(data,report)
