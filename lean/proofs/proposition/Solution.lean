-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Quantum.Codes.KhesinLiBipartiteEncoderEquivalence

open D5.S3.Quantum.Codes.KhesinLiEquivalenceClasses (Step)

private theorem khesinLiStepToUpstream {k n : ℕ} {G H : SimpleGraph (Fin k ⊕ Fin n)}
    (h : KhesinLiEncoderStep G H) : Step G H := by
  cases h with
  | complement v => exact Step.complement G v
  | permuteOutputs σ => exact Step.permuteOutputs G σ
  | permuteInputs τ => exact Step.permuteInputs G τ
  | rowOperation i j hij => exact Step.rowOperation G i j hij
  | removeInputEdge i j => exact Step.removeInputEdge G i j

theorem wishpool_solution : wishpool_target_prop := by
  intro k n G H hG hH h
  exact D5.S3.Quantum.Codes.KhesinLiBipartiteEncoderEquivalence.result
    k n G H hG hH (Relation.EqvGen.mono (fun _ _ hStep => khesinLiStepToUpstream hStep) G H h)
