import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-- Add input row j to input row i over the binary field. Keep all other adjacencies. -/
def khesinLiAddInputRow {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (i j : Fin k) : SimpleGraph (Fin k ⊕ Fin n) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | Sum.inl a, Sum.inr o =>
        if a = i then Xor (G.Adj (Sum.inl i) (Sum.inr o)) (G.Adj (Sum.inl j) (Sum.inr o))
        else G.Adj x y
    | Sum.inr o, Sum.inl a =>
        if a = i then Xor (G.Adj (Sum.inl i) (Sum.inr o)) (G.Adj (Sum.inl j) (Sum.inr o))
        else G.Adj x y
    | _, _ => G.Adj x y

/-- The five graph moves acting on encoders with local Clifford decorations erased. -/
inductive KhesinLiEncoderStep {k n : ℕ} :
    SimpleGraph (Fin k ⊕ Fin n) → SimpleGraph (Fin k ⊕ Fin n) → Prop
  | complement (G : SimpleGraph (Fin k ⊕ Fin n)) (v : Fin k ⊕ Fin n) :
      KhesinLiEncoderStep G
        (SimpleGraph.fromRel fun x y => Xor (G.Adj x y) (G.Adj v x ∧ G.Adj v y))
  | permuteOutputs (G : SimpleGraph (Fin k ⊕ Fin n)) (σ : Equiv.Perm (Fin n)) :
      KhesinLiEncoderStep G (G.map (Equiv.sumCongr (Equiv.refl (Fin k)) σ).toEmbedding)
  | permuteInputs (G : SimpleGraph (Fin k ⊕ Fin n)) (τ : Equiv.Perm (Fin k)) :
      KhesinLiEncoderStep G (G.map (Equiv.sumCongr τ (Equiv.refl (Fin n))).toEmbedding)
  | rowOperation (G : SimpleGraph (Fin k ⊕ Fin n)) (i j : Fin k) (h : i ≠ j) :
      KhesinLiEncoderStep G (khesinLiAddInputRow G i j)
  | removeInputEdge (G : SimpleGraph (Fin k ⊕ Fin n)) (i j : Fin k) :
      KhesinLiEncoderStep G (G.deleteEdges {s(Sum.inl i, Sum.inl j)})

/-- The permitted moves between bipartite forms. -/
def khesinLiBipartiteStep {k n : ℕ} (G H : SimpleGraph (Fin k ⊕ Fin n)) : Prop :=
  (∃ σ : Equiv.Perm (Fin n),
    H = G.map (Equiv.sumCongr (Equiv.refl (Fin k)) σ).toEmbedding) ∨
  (∃ τ : Equiv.Perm (Fin k),
    H = G.map (Equiv.sumCongr τ (Equiv.refl (Fin n))).toEmbedding) ∨
  (∃ i j : Fin k, i ≠ j ∧ H = khesinLiAddInputRow G i j)

/-- Khesin and Li, Conjecture 8.3 for operation-generated classes of simple graphs. -/
def wishpool_target_prop : Prop :=
  ∀ k n : ℕ, ∀ G H : SimpleGraph (Fin k ⊕ Fin n),
    G.IsBipartiteWith {v | v.isLeft} {v | v.isRight} →
      H.IsBipartiteWith {v | v.isLeft} {v | v.isRight} →
      Relation.EqvGen KhesinLiEncoderStep G H →
      Relation.ReflTransGen khesinLiBipartiteStep G H
