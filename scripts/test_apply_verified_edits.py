"""Regression for inline mathematics in a right-to-left Word paragraph."""
import unittest
from xml.etree import ElementTree

from apply_verified_edits import apply_edits


class InlineMathTest(unittest.TestCase):
    def test_two_equations_in_rtl_prose(self):
        w = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
        m = '{http://schemas.openxmlformats.org/officeDocument/2006/math}'
        source = (
            '<w:document xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" '
            'xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml"><w:body>'
            '<w:p w14:paraId="11111111"><w:r><w:rPr><w:rtl/></w:rPr>'
            '<w:t>البرهان</w:t></w:r></w:p></w:body></w:document>'
        ).encode()
        parts = ['من ', {'math': '¬¬∃x P(x)'}, ' إلى ', {'math': '∃x P(x)'}, ' في الجهة']
        edit = {
            'status': 'approved', 'locator': 'document:00001', 'para_id': '11111111',
            'runs': [], 'evidence': ['document:00001'], 'inference_effect': 'اختبار العرض',
            'dependent_review': 'اختبار', 'insert_after': {'para_id': '22222222', 'parts': parts},
        }
        root = ElementTree.fromstring(apply_edits(source, [edit]))
        original, inserted = root.findall(f'.//{w}p')
        self.assertEqual(original.find(f'.//{w}t').text, 'البرهان')
        self.assertEqual([n.tag for n in inserted], [w+'r', m+'oMath', w+'r', m+'oMath', w+'r'])
        self.assertEqual([n.text for n in inserted.iter(w+'t')], parts[::2])
        for equation, expected in zip(inserted.iter(m+'oMath'), parts[1::2], strict=True):
            self.assertEqual(equation.find(f'.//{m}t').text, expected['math'])
            self.assertEqual(equation.find(f'.//{w}rtl').get(w+'val'), '0')
        self.assertTrue(all(n.find(f'.//{w}rtl') is not None for n in inserted.findall(w+'r')))
