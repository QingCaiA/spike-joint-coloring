# Attribution and licensing

Copyright © 2026 QingCaiA. This release applies the [MIT License](LICENSE) to the source code, scripts and configuration. The research note, explanations, tables and other original non-code text in this repository are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). When reusing the text, credit QingCaiA, link to [this work](https://github.com/QingCaiA/spike-joint-coloring) and the license, and indicate changes. Suggested credit is “QingCaiA, Joint coloring in the critical band, 2026, with Codex assistance.”

QingCaiA selected the research program and authorized release. OpenAI Codex contributed mathematical exploration, proof development, Lean implementation, validation, literature checks and drafting. No external review or endorsement is implied.

## Source provenance

The [blob ledger](verification/baseline.txt) records all 26 unchanged Lean modules taken from QingCaiA's [spike-last-residue at e0b2818](https://github.com/QingCaiA/spike-last-residue/tree/e0b28186f69776b5c22899ec90dd93407912b87f). It includes the original Spike and Solution subtrees used there, plus Last/Stagger.lean. Earlier origins are [spike-classification at 6bd7ea6](https://github.com/QingCaiA/spike-classification/tree/6bd7ea65b25b8c7ed2b20b70ba8e4fb7d55ae1ba) and [interval-spike-squares at 21b14ea](https://github.com/QingCaiA/interval-spike-squares/tree/21b14ea1ce39cfebfb960d97af740a47cae97c4a). Audit.lean and verify.py adapt the verification infrastructure in spike-last-residue. The periodic binning argument in Joint/Upper.lean adapts Spike/Arc.lean and retains its explicit period.

These are same-account materials. No separate license file was found in the three cited source snapshots. The source license here applies to this release under the account owner's instructions. It makes no assertion about blanket permissions on other snapshots. No third-party papers or software packages are bundled. Lean, Lake, Python and linked papers remain subject to their own terms.
