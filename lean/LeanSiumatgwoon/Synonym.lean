import LeanSiumatgwoon.Basic

/-!
On a simple siumatgwoon, divisor compatibility collapses synonymy to equality.
-/

structure Synonym (S : Type) extends Simple S where
  syn : S → S → Prop
  syn_refl : ∀ a, syn a a
  syn_symm : ∀ a b, syn a b → syn b a
  syn_trans : ∀ a b c, syn a b → syn b c → syn a c
  /-- S6: synonymous objects have the same divisors. -/
  s6 : ∀ a b, syn a b → ∀ x, const x a ↔ const x b

theorem syn_eq {S : Type} (M : Synonym S) {a b : S} (h : M.syn a b) : a = b := by
  have hab : M.const a b := (M.s6 a b h a).mp (M.reflex a)
  have hba : M.const b a := (M.s6 a b h b).mpr (M.reflex b)
  exact M.antisym a b hab hba
