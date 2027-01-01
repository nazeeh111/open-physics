"""An absent proof must never activate the optimizer in verification mode."""
import json
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch
from quantum_ruler.__main__ import dispatch, parser
from quantum_ruler.spectra import read_json, verify, same_json
from quantum_ruler.counts import count_report
from quantum_ruler.parity import parity_report


class Contract(TestCase):
    def test_cli_rejects_missing_report_without_solving(self):
        with patch('quantum_ruler.linear.solve', side_effect=AssertionError("ran search")):
            for path in sorted(Path("examples").glob("*.json")):
                supplied=Path("reports")/path.name
                args=parser().parse_args(["verify",str(path),str(supplied)])
                data=read_json(path)
                for invalid in (None,False,0,1.0,"",[],{}):
                    with self.subTest(source=path,value=invalid):
                        with patch('quantum_ruler.__main__.read_json',side_effect=[data,invalid]):
                            with self.assertRaises(ValueError):
                                dispatch(args)

    def test_real_reports_without_solving(self):
        with patch('quantum_ruler.linear.solve', side_effect=AssertionError("ran search")):
            for path in sorted(Path("examples").glob("*.json")):
                args=parser().parse_args(["verify",str(path),str(Path("reports")/path.name)])
                self.assertTrue(dispatch(args)["verified"])

    def test_confusable_numbers(self):
        self.assertFalse(same_json(True,1))
        self.assertFalse(same_json(1.0,1))
        self.assertTrue(same_json({"a":1,"b":2},{"b":2,"a":1}))
        f="counts.json"
        data=read_json(Path("examples")/f)
        r=read_json(Path("reports")/f)
        r["tail_parameter"]=float(r["tail_parameter"])
        with self.assertRaises(ValueError):
            count_report(data,r)

    def test_proof_fields_are_typed(self):
        data=read_json(Path("examples/relative.json"))
        report=read_json(Path("reports/relative.json"))
        for bad in (False,0.0,0):
            r=json.loads(json.dumps(report))
            seq=r["certificate"]["multipliers"]
            seq[seq.index("0")]=bad
            with self.assertRaises(ValueError):
                parity_report(data,r)
        report["certificate"]["claim"]="unsupported"
        with self.assertRaises(ValueError):
            parity_report(data,report)
        with self.assertRaises(ValueError):
            verify(read_json(Path("examples/unknown.json")),None)
