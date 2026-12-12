# Blinded grading procedure

Read the answer, frozen rubric, common assumptions, and equivalence note in each blinded packet. Grade each dimension independently and record the mathematical evidence in a short justification.

- **Location** compares the structured step field to the exact numbered step in the rubric. A later consequence of the error does not qualify. If the prose conflicts with the step field, assess its mathematical content under diagnosis and repair.
- **Diagnosis** is true when the answer identifies the actual defect, including a needed condition, incorrect inference, or missing branch where applicable. Naming a general topic or saying an inference is invalid is insufficient. An incorrect step number does not preclude a mathematically correct diagnosis.
- **Repair** is true when the answer supplies a valid replacement for the defective inference under the given assumptions and gives enough reasoning to justify it. Read the explanation and replacement together. Accept equivalent arguments and sufficiently specified English reasoning without tactic names or Lean syntax. Where an answer offers multiple corrections, credit a sufficient correction if the other suggestions do not contradict or invalidate it.

Use the same criteria throughout. Keep rubric ambiguity, suspect intrinsic validity, or a possible mismatch between representations in separate QA notes, with identifiers and mathematical reasons for adjudication. Keep the primary grades aligned with the frozen rubric. Do not infer missing reasoning from a rubric phrase the answer merely repeats.

For source matching, check that the same numbered step makes the same mathematical inference on the same assumptions and that the proposed local fix supports the same downstream proof. A Lean failure at that line is necessary evidence but can also result from elaboration or an earlier scope problem. Check whether either representation discloses a missing condition, lemma, or fix more directly than the other. Source matching requires both source versions and is separate from blinded grading. During grading, flag possible mismatches using only the packet evidence and defer source inspection to adjudication.

The primary endpoint is the conjunction of the three judgments. This is a single-reviewer assessment, so no inter-rater agreement estimate is available.
