"""Negative controls for archive validation. Never changes the released inputs."""
from contextlib import redirect_stdout
import io
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import paper


class BundleChecks(unittest.TestCase):
    def test_archive(self):
        files = paper.inputs()
        with redirect_stdout(io.StringIO()), paper.bundle() as root:
            for name, source in files.items():
                self.assertEqual(source.read_bytes(), (root / name).read_bytes())

    def test_bad_member(self):
        files = paper.inputs()
        source = files[paper.SOURCE].read_bytes()
        examples = [
            ([], 'missing archive members'),
            ([('extra', source)], 'unexpected member'),
            ([('../outside', source)], 'unexpected member'),
            ([(paper.SOURCE, b'X' + source[1:])], 'bundle mismatch'),
            ([(paper.SOURCE, source), (paper.SOURCE, source)], 'unexpected member'),
            ([(paper.SOURCE, None)], 'complementary.tex'),
        ]
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'source.tar.gz'
            for entries, error in examples:
                with tarfile.open(path, 'w:gz') as archive:
                    for name, data in entries:
                        member = tarfile.TarInfo(name)
                        if data is None:
                            member.type = tarfile.SYMTYPE
                            member.linkname = 'foo'
                            archive.addfile(member)
                        else:
                            member.size = len(data)
                            archive.addfile(member, io.BytesIO(data))
                with self.assertRaisesRegex(ValueError, error), paper.bundle(path):
                    self.fail('accepted a modified package')

    def test_changed_proof(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp)
            (base / 'anc').mkdir()
            (base / 'anc' / 'x.py').write_bytes(b'# edited\n')
            (base / 'proof.sha256').write_text('0' * 64 + '  anc/x.py\n')
            with patch.object(paper, 'HERE', base), self.assertRaisesRegex(ValueError, 'anc/x.py'):
                paper.inputs()


if __name__ == '__main__':
    unittest.main()
