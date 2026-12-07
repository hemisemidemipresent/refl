import Refl

/-!
# Frozen statements

The output of this file is compared against `scripts/signatures.expected` by
`scripts/check.sh`. Changing any of these types needs explicit approval from the user;
then regenerate with `scripts/check.sh --update-signatures` and commit both together.

Only *statements* are frozen: `#print` for inductive types and structures, `#check @` for
theorems. Definitions whose bodies are still `sorry` (`Term.lt`, …) are deliberately absent.
-/

-- Syntax and theory
#print Arai.Formula
#print Arai.IsSigma
#print Arai.IsPi
#print Arai.KPAxiom
#print Arai.KPDeriv
-- Notation system
#print Arai.Term
#print Arai.Hull
#print Arai.OTWellFounded
#check @Arai.OT.lt_irrefl'
#check @Arai.OT.lt_trans'
#check @Arai.OT.lt_trichotomy'
#check @Arai.Hull.hull_iff_Kδ
-- RS and derivations
#print Arai.RSTerm
#print Arai.Sentence
#print Arai.Inf
#print Arai.RuleOK
#print Arai.Deriv
-- Lemmas 4.7–4.12
#check @Arai.Deriv.weaken
#check @Arai.Deriv.erase
#check @Arai.Deriv.taut
#check @Arai.Deriv.inversion
#check @Arai.Deriv.bounded
#check @Arai.Deriv.persist
#check @Arai.Deriv.predCutElim
-- Main results
#check @Arai.embedding
#check @Arai.lemma_5_1
#check @Arai.lemma_5_2
#check @Arai.theorem_1_1
