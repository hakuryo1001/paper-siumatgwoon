import LeanSiumatgwoon.Order

/-!
The free siumatgwoon on a set of variables, and the embedding of a coherent one.
-/

inductive Term (X : Type) where
  | var : X → Term X
  | app : Term X → Term X → Term X
  deriving DecidableEq

namespace Term

variable {X : Type}

def size : Term X → Nat
  | var _ => 1
  | app l r => size l + size r

theorem size_pos (t : Term X) : 1 ≤ size t := by
  induction t with
  | var _ => simp [size]
  | app _ _ ihl ihr =>
    simp [size]
    omega

def Subterm : Term X → Term X → Prop
  | t, var x => t = var x
  | t, app l r => t = app l r ∨ Subterm t l ∨ Subterm t r

theorem subterm_refl (t : Term X) : Subterm t t := by
  cases t with
  | var _ => simp [Subterm]
  | app _ _ => simp [Subterm]

theorem subterm_trans {a b c : Term X} (hab : Subterm a b) (hbc : Subterm b c) : Subterm a c := by
  induction c generalizing a b with
  | var x =>
    simp [Subterm] at hbc
    subst hbc
    exact hab
  | app l r ihl ihr =>
    simp [Subterm] at hbc ⊢
    rcases hbc with rfl | hbc | hbc
    · exact hab
    · exact Or.inr (Or.inl (ihl hab hbc))
    · exact Or.inr (Or.inr (ihr hab hbc))

theorem subterm_size {a b : Term X} (h : Subterm a b) : size a ≤ size b := by
  induction b generalizing a with
  | var x =>
    simp [Subterm] at h
    subst h
    exact Nat.le_refl _
  | app l r ihl ihr =>
    simp [Subterm] at h
    rcases h with rfl | h | h
    · exact Nat.le_refl _
    · have := ihl h
      have := size_pos r
      simp [size] at this ⊢
      omega
    · have := ihr h
      have := size_pos l
      simp [size] at this ⊢
      omega

theorem subterm_lt {a b : Term X} (h : Subterm a b) (hne : a ≠ b) : size a < size b := by
  cases b with
  | var x =>
    simp [Subterm] at h
    exact (hne h).elim
  | app l r =>
    simp [Subterm] at h
    rcases h with rfl | h | h
    · exact (hne rfl).elim
    · have := subterm_size h
      have := size_pos r
      simp [size] at this ⊢
      omega
    · have := subterm_size h
      have := size_pos l
      simp [size] at this ⊢
      omega

theorem subterm_antisym {a b : Term X} (hab : Subterm a b) (hba : Subterm b a) : a = b := by
  classical
  by_cases h : a = b
  · exact h
  · have := subterm_lt hab h
    have := subterm_size hba
    omega

def subterms : Term X → List (Term X)
  | var x => [var x]
  | app l r => app l r :: subterms l ++ subterms r

theorem subterm_mem {a t : Term X} : Subterm a t ↔ a ∈ subterms t := by
  induction t generalizing a with
  | var x => simp [Subterm, subterms]
  | app l r ihl ihr =>
    simp [Subterm, subterms, ihl, ihr, List.mem_append]

def map {β : Type} (f : X → β) : Term X → Term β
  | var x => var (f x)
  | app l r => app (map f l) (map f r)

theorem subterm_map {β : Type} {f : X → β} {a b : Term X} (h : Subterm a b) :
    Subterm (map f a) (map f b) := by
  induction b generalizing a with
  | var x =>
    simp [Subterm] at h
    subst h
    simp [map, Subterm]
  | app l r ihl ihr =>
    simp [Subterm, map] at h ⊢
    rcases h with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ihl h))
    · exact Or.inr (Or.inr (ihr h))

theorem map_injective {β : Type} {f : X → β} (hf : ∀ a b, f a = f b → a = b) {t u : Term X}
    (h : map f t = map f u) : t = u := by
  induction t generalizing u with
  | var x =>
    cases u with
    | var y =>
      simp [map] at h
      simp [hf _ _ h]
    | app _ _ => simp [map] at h
  | app l r ihl ihr =>
    cases u with
    | var _ => simp [map] at h
    | app l' r' =>
      simp [map] at h
      rcases h with ⟨hl, hr⟩
      simp [ihl hl, ihr hr]

def expand : Term X → Tree (Term X)
  | var x => .leaf (var x)
  | app l r => .node (expand l) (expand r)

def base : Siumatgwoon (Term X) where
  comp a b := some (app a b)
  const := Subterm
  reflex := subterm_refl
  trans := fun _ _ _ => subterm_trans
  comp_const := by
    intro a b c h
    simp at h
    subst h
    exact ⟨Or.inr (Or.inl (subterm_refl a)), Or.inr (Or.inr (subterm_refl b))⟩

theorem expand_eval (t : Term X) : base.eval (expand t) = some t := by
  induction t with
  | var x => simp [expand, Siumatgwoon.eval]
  | app l r ihl ihr =>
    rw [expand, base.eval_node ihl ihr]
    rfl

theorem expand_length (t : Term X) : (expand t).length = size t := by
  induction t with
  | var _ => simp [expand, size]
  | app _ _ ihl ihr => simp [expand, size, ihl, ihr]

theorem eval_bound {tr : Tree (Term X)} {t : Term X} (h : base.eval tr = some t) :
    tr.length ≤ size t ∧ (tr.length = size t → tr = expand t) := by
  induction tr generalizing t with
  | leaf u =>
    simp [Siumatgwoon.eval] at h
    subst h
    refine ⟨u.size_pos, ?_⟩
    intro hlen
    cases u with
    | var _ => rfl
    | app l r =>
      have := l.size_pos
      have := r.size_pos
      simp [size] at hlen
      omega
  | node l r ihl ihr =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      simp [base] at h
      subst h
      obtain ⟨hl, hl'⟩ := ihl hL
      obtain ⟨hr, hr'⟩ := ihr hR
      refine ⟨?_, ?_⟩
      · simp [size]
        omega
      · intro hlen
        have ha : l.length = size a := by simp [size] at hlen; omega
        have hb : r.length = size b := by simp [size] at hlen; omega
        simp [expand, hl' ha, hr' hb]
    · simp at h

def simple : Simple (Term X) where
  toSiumatgwoon := base
  antisym := fun _ _ => subterm_antisym
  finite_comp := fun t => ⟨size t, fun tr h => (eval_bound h).1⟩
  finite_const := fun t => ⟨subterms t, fun y => subterm_mem⟩
  unique_longest := fun t => ⟨expand t, expand_eval t, fun tr h => by
    have hb := eval_bound h
    simpa [expand_length t] using hb.1, fun tr h hlen => by
    have hb := eval_bound h
    exact hb.2 (by simpa [expand_length t] using hlen)⟩

theorem factor_eq_subterm {a b : Term X} : simple.Factor a b ↔ Subterm a b := by
  constructor
  · intro h
    simpa using simple.factor_const h
  · intro h
    induction b generalizing a with
    | var x =>
      simp [Subterm] at h
      subst h
      exact simple.factor_refl _
    | app l r ihl ihr =>
      simp [Subterm] at h
      rcases h with rfl | h | h
      · exact simple.factor_refl _
      · obtain ⟨tr, ht, hv⟩ := ihl h
        refine ⟨.node tr (.leaf r), ?_, by simp [hv]⟩
        · rw [Siumatgwoon.IsDecomp, simple.toSiumatgwoon.eval_node ht (by simp : base.eval (.leaf r) = some r)]
          rfl
      · obtain ⟨tr, ht, hv⟩ := ihr h
        refine ⟨.node (.leaf l) tr, ?_, by simp [hv]⟩
        · rw [Siumatgwoon.IsDecomp, simple.toSiumatgwoon.eval_node (by simp : base.eval (.leaf l) = some l) ht]
          rfl

theorem elemental_iff_var {t : Term X} : simple.IsElemental t ↔ ∃ x, t = var x := by
  constructor
  · intro he
    cases t with
    | var x => exact ⟨x, rfl⟩
    | app l r =>
      have heval : simple.toSiumatgwoon.eval (.node (.leaf l) (.leaf r)) = some (app l r) := by
        rw [simple.toSiumatgwoon.eval_node (by simp : base.eval (.leaf l) = some l)
          (by simp : base.eval (.leaf r) = some r)]
        rfl
      exact (he _ heval (by simp [Tree.Nontrivial])).elim
  · intro ⟨x, hx⟩
    subst hx
    intro tr ht hn
    cases tr with
    | leaf _ => simp [Tree.Nontrivial] at hn
    | node l r =>
      simp only [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
      split at ht
      · injection ht with ht
        cases ht
      · simp at ht

end Term

namespace Siumatgwoon

variable {S : Type} (M : Siumatgwoon S)

theorem eval_replace {z : Zip S} {s t : Tree S} {v x : S}
    (hs : M.eval s = some v) (ht : M.eval t = some v) (h0 : M.eval (z.plug s) = some x) :
    M.eval (z.plug t) = some x := by
  induction z generalizing x with
  | top =>
    simp [Zip.plug] at h0 ⊢
    rw [hs] at h0
    cases h0
    exact ht
  | left z r ih =>
    have hform (u : Tree S) : M.eval ((Zip.left z r).plug u) =
        match M.eval (z.plug u), M.eval r with
        | some a, some b => M.comp a b
        | _, _ => none := rfl
    rw [hform s] at h0
    rw [hform t]
    cases hL : M.eval (z.plug s) with
    | none => simp [hL] at h0
    | some a =>
      cases hR : M.eval r with
      | none => simp [hL, hR] at h0
      | some b =>
        simp [hL, hR] at h0
        have hplug := ih (x := a) hL
        simp [hplug, hR, h0]
  | right l z ih =>
    have hform (u : Tree S) : M.eval ((Zip.right l z).plug u) =
        match M.eval l, M.eval (z.plug u) with
        | some a, some b => M.comp a b
        | _, _ => none := rfl
    rw [hform s] at h0
    rw [hform t]
    cases hL : M.eval l with
    | none => simp [hL] at h0
    | some a =>
      cases hR : M.eval (z.plug s) with
      | none => simp [hL, hR] at h0
      | some b =>
        simp [hL, hR] at h0
        have hplug := ih (x := b) hR
        simp [hL, hplug, h0]

end Siumatgwoon

namespace Simple

variable {S : Type} (M : Simple S)

def treeTerm {α : Type} : Tree α → Term α
  | .leaf v => .var v
  | .node l r => .app (treeTerm l) (treeTerm r)

theorem treeTerm_injective {α : Type} {t u : Tree α} (h : treeTerm t = treeTerm u) : t = u := by
  induction t generalizing u with
  | leaf v =>
    cases u with
    | leaf w =>
      simp [treeTerm] at h
      simp [h]
    | node _ _ => simp [treeTerm] at h
  | node l r ihl ihr =>
    cases u with
    | leaf _ => simp [treeTerm] at h
    | node l' r' =>
      simp [treeTerm] at h
      rcases h with ⟨hl, hr⟩
      simp [ihl hl, ihr hr]

theorem treeTerm_sub {α : Type} {u : Term α} {t : Tree α} (h : Term.Subterm u (treeTerm t)) :
    ∃ z : Zip α, ∃ s : Tree α, z.plug s = t ∧ treeTerm s = u := by
  induction t generalizing u with
  | leaf v =>
    simp [treeTerm, Term.Subterm] at h
    subst h
    exact ⟨.top, .leaf v, rfl, rfl⟩
  | node l r ihl ihr =>
    simp [treeTerm, Term.Subterm] at h
    rcases h with rfl | h | h
    · exact ⟨.top, .node l r, rfl, rfl⟩
    · obtain ⟨z, s, hz, hs⟩ := ihl h
      refine ⟨.left z r, s, ?_, hs⟩
      simp [Zip.plug, hz]
    · obtain ⟨z, s, hz, hs⟩ := ihr h
      refine ⟨.right l z, s, ?_, hs⟩
      simp [Zip.plug, hz]

def lift (t : Tree S) (h : ∀ v ∈ t.leaves, M.IsElemental v) : Term {v // M.IsElemental v} :=
  match t with
  | .leaf v => .var ⟨v, h v (by simp)⟩
  | .node l r =>
    .app (lift l (fun v hv => h v (by simp [hv])))
         (lift r (fun v hv => h v (by simp [hv])))

theorem lift_irrel {t : Tree S} (h₁ h₂ : ∀ v ∈ t.leaves, M.IsElemental v) :
    M.lift t h₁ = M.lift t h₂ := by
  induction t with
  | leaf v =>
    simp [lift]
  | node l r ihl ihr =>
    simp [lift, ihl, ihr]

theorem lift_eq {t₁ t₂ : Tree S} (h : t₁ = t₂)
    (h₁ : ∀ v ∈ t₁.leaves, M.IsElemental v) (h₂ : ∀ v ∈ t₂.leaves, M.IsElemental v) :
    M.lift t₁ h₁ = M.lift t₂ h₂ := by
  subst h
  exact M.lift_irrel h₁ h₂

theorem lift_treeTerm {t : Tree S} (h : ∀ v ∈ t.leaves, M.IsElemental v) :
    Term.map Subtype.val (M.lift t h) = treeTerm t := by
  induction t with
  | leaf v => simp [lift, treeTerm, Term.map]
  | node l r ihl ihr => simp [lift, treeTerm, Term.map, ihl, ihr]

noncomputable def delta (x : S) : Term {v // M.IsElemental v} :=
  M.lift (M.longest x) (M.longest_elemental x)

theorem eval_subtree {z : Zip S} {s : Tree S} {x : S}
    (h : M.toSiumatgwoon.eval (z.plug s) = some x) : ∃ v, M.toSiumatgwoon.eval s = some v := by
  induction z generalizing x with
  | top =>
    exact ⟨x, by simpa [Zip.plug] using h⟩
  | left z r ih =>
    have hform : M.toSiumatgwoon.eval ((Zip.left z r).plug s) =
        match M.toSiumatgwoon.eval (z.plug s), M.toSiumatgwoon.eval r with
        | some a, some b => M.comp a b
        | _, _ => none := rfl
    rw [hform] at h
    cases hL : M.toSiumatgwoon.eval (z.plug s) with
    | none => simp [hL] at h
    | some a => exact ih hL
  | right l z ih =>
    have hform : M.toSiumatgwoon.eval ((Zip.right l z).plug s) =
        match M.toSiumatgwoon.eval l, M.toSiumatgwoon.eval (z.plug s) with
        | some a, some b => M.comp a b
        | _, _ => none := rfl
    rw [hform] at h
    cases hL : M.toSiumatgwoon.eval l with
    | none => simp [hL] at h
    | some a =>
      cases hR : M.toSiumatgwoon.eval (z.plug s) with
      | none => simp [hL, hR] at h
      | some b => exact ih hR

theorem plug_longest {x : S} {z : Zip S} {s : Tree S} {v : S}
    (hz : z.plug s = M.longest x) (hv : M.toSiumatgwoon.eval s = some v) : s = M.longest v := by
  have hroot : M.toSiumatgwoon.eval (z.plug s) = some x := by simpa [hz] using M.longest_eval x
  have hnew := Siumatgwoon.eval_replace M.toSiumatgwoon hv (M.longest_eval v) hroot
  have hs := Siumatgwoon.length_plug z v s
  have hvlen := Siumatgwoon.length_plug z v (M.longest v)
  have hmax := M.longest_max hnew
  have hle : s.length ≤ (M.longest v).length := M.longest_max hv
  rw [← hz] at hmax
  rw [hs, hvlen] at hmax
  have heq : s.length = (M.longest v).length := by
    have hA : 1 ≤ (z.plug (.leaf v)).length + s.length := by
      have := (z.plug (.leaf v)).length_pos
      omega
    have hB : 1 ≤ (z.plug (.leaf v)).length + (M.longest v).length := by
      have := (z.plug (.leaf v)).length_pos
      omega
    have hmax' := Nat.add_le_add_right hmax 1
    rw [Nat.sub_add_cancel hA, Nat.sub_add_cancel hB] at hmax'
    omega
  exact M.longest_unique hv heq

theorem delta_injective {x y : S} (h : M.delta x = M.delta y) : x = y := by
  have hx := M.lift_treeTerm (t := M.longest x) (M.longest_elemental x)
  have hy := M.lift_treeTerm (t := M.longest y) (M.longest_elemental y)
  have htrees : treeTerm (M.longest x) = treeTerm (M.longest y) := by
    simpa [delta, hx, hy] using congrArg (Term.map Subtype.val) h
  have ht := treeTerm_injective htrees
  have hx' := M.longest_eval x
  simp [ht] at hx'
  have : some x = some y := hx'.symm.trans (M.longest_eval y)
  injection this

theorem subterm_delta_factor {y : S} {u : Term {v // M.IsElemental v}}
    (hu : Term.Subterm u (M.delta y)) : ∃ x, M.Factor x y ∧ M.delta x = u := by
  have hmap : Term.Subterm (Term.map Subtype.val u) (treeTerm (M.longest y)) := by
    simpa [delta, M.lift_treeTerm (t := M.longest y) (M.longest_elemental y)] using
      Term.subterm_map (f := Subtype.val) hu
  obtain ⟨z, s, hz, hs⟩ := treeTerm_sub hmap
  have hroot : M.toSiumatgwoon.eval (z.plug s) = some y := by simpa [hz] using M.longest_eval y
  obtain ⟨v, hv⟩ := M.eval_subtree hroot
  have hs_long : s = M.longest v := M.plug_longest hz hv
  have hleaves : ∀ w ∈ s.leaves, M.IsElemental w := by
    intro w hw
    exact M.longest_elemental y w (by simpa [hz] using Zip.mem_leaves_plug z s hw)
  have hfac : M.Factor v y := by
    refine ⟨z.plug (.leaf v), ?_, Zip.mem_leaves_plug z (.leaf v) (by simp)⟩
    exact Siumatgwoon.eval_replace M.toSiumatgwoon hv (by simp) hroot
  have hdu : M.delta v = u := by
    have hu' : M.lift s hleaves = u :=
      Term.map_injective (fun _ _ h => Subtype.ext h)
        (by simpa [M.lift_treeTerm (t := s) hleaves, hs])
    exact (M.lift_eq hs_long.symm (M.longest_elemental v) hleaves).trans hu'
  exact ⟨v, hfac, hdu⟩

def Coherent : Prop :=
  ∀ ⦃a b c : S⦄, M.comp a b = some c → M.delta c = .app (M.delta a) (M.delta b)

theorem factor_of_delta_subterm {x y : S} (h : Term.Subterm (M.delta x) (M.delta y)) :
    M.Factor x y := by
  obtain ⟨x', hf, he⟩ := M.subterm_delta_factor h
  simpa [M.delta_injective he] using hf

theorem delta_subterm_of_factor (hC : M.Coherent) {x y : S} (h : M.Factor x y) :
    Term.Subterm (M.delta x) (M.delta y) := by
  obtain ⟨t, ht, hv⟩ := h
  induction t generalizing x y with
  | leaf z =>
    simp at hv
    simp [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
    have hxy : x = y := by rw [hv, ht]
    simpa [hxy] using Term.subterm_refl (M.delta y)
  | node l r ihl ihr =>
    obtain ⟨a, b, hl, hr, hc⟩ := M.decomp_children ht
    simp [Tree.leaves] at hv
    have hco := hC hc
    rcases hv with hv | hv
    · have hsub := ihl hl hv
      simpa [hco, Term.Subterm] using Or.inr (Or.inl hsub)
    · have hsub := ihr hr hv
      simpa [hco, Term.Subterm] using Or.inr (Or.inr hsub)

theorem factor_iff_delta_subterm (hC : M.Coherent) {x y : S} :
    M.Factor x y ↔ Term.Subterm (M.delta x) (M.delta y) :=
  ⟨M.delta_subterm_of_factor hC, M.factor_of_delta_subterm⟩

theorem delta_preserves_const (hC : M.Coherent)
    (hfac : ∀ a b, M.const a b → M.Factor a b) {x y : S} (h : M.const x y) :
    Term.Subterm (M.delta x) (M.delta y) :=
  (M.factor_iff_delta_subterm hC).mp (hfac x y h)

theorem free_longest_expand {X : Type} (t : Term X) :
    Term.simple.longest t = Term.expand t := by
  have hmax := Term.simple.longest_max (Term.expand_eval t)
  have hother := (Term.eval_bound (Term.simple.longest_eval t)).1
  have hex := Term.expand_length t
  have hlen : (Term.expand t).length = (Term.simple.longest t).length := by omega
  exact (Term.simple.longest_unique (Term.expand_eval t) hlen).symm

theorem free_coherent {X : Type} : (Term.simple (X := X)).Coherent := by
  intro a b c h
  have hc : c = .app a b := by
    change some (.app a b) = some c at h
    injection h with h
    exact h.symm
  subst hc
  have ha := free_longest_expand a
  have hb := free_longest_expand b
  have hab := free_longest_expand (.app a b)
  simp [Term.expand] at hab
  simp [Simple.delta, ha, hb, hab, Simple.lift]

end Simple
