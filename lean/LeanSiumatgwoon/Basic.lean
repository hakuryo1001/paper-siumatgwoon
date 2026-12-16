/-
  Partial composition, decomposition trees, and the simple axioms.
  Totality is not a field: for `Prop` it is the law of excluded middle, and no
  proof uses it. Constitution is a preorder, not a total one.
-/

inductive Tree (S : Type) where
  | leaf : S → Tree S
  | node : Tree S → Tree S → Tree S
  deriving Inhabited

namespace Tree

variable {S : Type}

def leaves : Tree S → List S
  | leaf x => [x]
  | node l r => leaves l ++ leaves r

def length (t : Tree S) : Nat := (leaves t).length

def Nontrivial : Tree S → Prop
  | leaf _ => False
  | node _ _ => True

@[simp] theorem leaves_leaf (x : S) : leaves (leaf x) = [x] := rfl
@[simp] theorem leaves_node (l r : Tree S) : leaves (node l r) = leaves l ++ leaves r := rfl
@[simp] theorem length_leaf (x : S) : length (leaf x) = 1 := rfl
@[simp] theorem length_node (l r : Tree S) : length (node l r) = length l + length r := by
  simp [length, List.length_append]

theorem length_pos (t : Tree S) : 1 ≤ length t := by
  induction t with
  | leaf x => simp
  | node l r ihl ihr =>
    simp
    omega

theorem nontrivial_length {t : Tree S} (h : t.Nontrivial) : 2 ≤ length t := by
  cases t with
  | leaf x => simp [Nontrivial] at h
  | node l r =>
    simp
    have := length_pos l
    have := length_pos r
    omega

theorem mem_leaves_node {l r : Tree S} {v : S} :
    v ∈ leaves (node l r) ↔ v ∈ leaves l ∨ v ∈ leaves r := by
  simp

end Tree

/-- A one-hole context in a decomposition tree. -/
inductive Zip (S : Type) where
  | top : Zip S
  | left : Zip S → Tree S → Zip S
  | right : Tree S → Zip S → Zip S

namespace Zip

variable {S : Type}

def plug : Zip S → Tree S → Tree S
  | top, t => t
  | left z r, t => .node (plug z t) r
  | right l z, t => .node l (plug z t)

@[simp] theorem plug_top (t : Tree S) : plug top t = t := rfl

theorem mem_leaves_plug (z : Zip S) (t : Tree S) {v : S} (hv : v ∈ t.leaves) :
    v ∈ (plug z t).leaves := by
  induction z generalizing t with
  | top => simpa [plug] using hv
  | left z r ih =>
    have := ih t hv
    simpa [plug, Tree.leaves] using Or.inl this
  | right l z ih =>
    have := ih t hv
    simpa [plug, Tree.leaves] using Or.inr this

theorem exists_zip_of_mem {t : Tree S} {v : S} (hv : v ∈ t.leaves) :
    ∃ z : Zip S, plug z (.leaf v) = t := by
  induction t with
  | leaf x =>
    simp at hv
    subst hv
    exact ⟨top, rfl⟩
  | node l r ihl ihr =>
    simp [Tree.leaves] at hv
    rcases hv with hv | hv
    · obtain ⟨z, hz⟩ := ihl hv
      exact ⟨left z r, by simp [plug, hz]⟩
    · obtain ⟨z, hz⟩ := ihr hv
      exact ⟨right l z, by simp [plug, hz]⟩

end Zip

structure Siumatgwoon (S : Type) where
  comp : S → S → Option S
  const : S → S → Prop
  reflex : ∀ a, const a a
  trans : ∀ a b c, const a b → const b c → const a c
  comp_const : ∀ a b c, comp a b = some c → const a c ∧ const b c

namespace Siumatgwoon

variable {S : Type} (M : Siumatgwoon S)

def eval : Tree S → Option S
  | .leaf x => some x
  | .node l r =>
    match eval l, eval r with
    | some a, some b => M.comp a b
    | _, _ => none

@[simp] theorem eval_leaf (x : S) : M.eval (.leaf x) = some x := rfl

theorem eval_node {l r : Tree S} {a b : S} (hl : M.eval l = some a) (hr : M.eval r = some b) :
    M.eval (.node l r) = M.comp a b := by
  simp [eval, hl, hr]

def IsDecomp (t : Tree S) (x : S) : Prop := M.eval t = some x

def Factors (v x : S) : Prop := ∃ t, M.IsDecomp t x ∧ v ∈ t.leaves

def Immediate (a b : S) : Prop :=
  (∃ c, M.comp a c = some b) ∨ (∃ c, M.comp c a = some b)

theorem factors_constitute {t : Tree S} {x v : S}
    (ht : M.IsDecomp t x) (hv : v ∈ t.leaves) : M.const v x := by
  induction t generalizing x with
  | leaf y =>
    simp only [IsDecomp, eval_leaf] at ht
    simp at hv
    injection ht with hyx
    subst hyx
    subst hv
    apply M.reflex
  | node l r ihl ihr =>
    simp only [IsDecomp, eval] at ht
    cases hL : M.eval l with
    | none => simp [hL] at ht
    | some a =>
      cases hR : M.eval r with
      | none => simp [hL, hR] at ht
      | some b =>
        simp [hL, hR] at ht
        simp [Tree.leaves] at hv
        rcases hv with hv | hv
        · exact M.trans v a x (ihl hL hv) (M.comp_const a b x ht).1
        · exact M.trans v b x (ihr hR hv) (M.comp_const a b x ht).2

theorem eval_plug {z : Zip S} {v x : S} {t : Tree S}
    (h0 : M.eval (z.plug (.leaf v)) = some x) (ht : M.eval t = some v) :
    M.eval (z.plug t) = some x := by
  induction z generalizing x with
  | top =>
    simp [Zip.plug] at h0
    cases h0
    simpa [Zip.plug] using ht
  | left z r ih =>
    simp only [Zip.plug, eval] at h0 ⊢
    cases hL : M.eval (z.plug (.leaf v)) with
    | none => simp [hL] at h0
    | some a =>
      cases hR : M.eval r with
      | none => simp [hL, hR] at h0
      | some b =>
        simp [hL, hR] at h0
        simp [ih hL, h0]
  | right l z ih =>
    simp only [Zip.plug, eval] at h0 ⊢
    cases hL : M.eval l with
    | none => simp [hL] at h0
    | some a =>
      cases hR : M.eval (z.plug (.leaf v)) with
      | none => simp [hL, hR] at h0
      | some b =>
        simp [hL, hR] at h0
        simp [ih hR, h0]

theorem length_plug (z : Zip S) (v : S) (t : Tree S) :
    (z.plug t).length = (z.plug (.leaf v)).length + t.length - 1 := by
  induction z with
  | top =>
    simp [Zip.plug]
  | left z r ih =>
    simp [Zip.plug, Tree.length_node]
    have hpos : 1 ≤ (z.plug (.leaf v)).length + t.length := by
      have := (z.plug (.leaf v)).length_pos
      omega
    omega
  | right l z ih =>
    simp [Zip.plug, Tree.length_node]
    have hpos : 1 ≤ (z.plug (.leaf v)).length + t.length := by
      have := (z.plug (.leaf v)).length_pos
      omega
    omega

end Siumatgwoon

structure Simple (S : Type) extends Siumatgwoon S where
  antisym : ∀ a b, const a b → const b a → a = b
  /-- Lengths of decompositions of `x` are bounded. -/
  finite_comp : ∀ x, ∃ N, ∀ t, toSiumatgwoon.eval t = some x → t.length ≤ N
  /-- The constituents of `x` are exactly the entries of some list. -/
  finite_const : ∀ x, ∃ l : List S, ∀ y, const y x ↔ y ∈ l
  /-- There is a unique decomposition of maximal length. -/
  unique_longest : ∀ x, ∃ t,
    toSiumatgwoon.eval t = some x ∧
    (∀ t', toSiumatgwoon.eval t' = some x → t'.length ≤ t.length) ∧
    (∀ t', toSiumatgwoon.eval t' = some x → t'.length = t.length → t' = t)

namespace Simple

variable {S : Type} (M : Simple S)

def sConst (a b : S) : Prop := M.const a b ∧ a ≠ b

theorem sConst_irrefl (a : S) : ¬ M.sConst a a := by
  intro h
  exact h.2 rfl

theorem sConst_trans {a b c : S} (hab : M.sConst a b) (hbc : M.sConst b c) : M.sConst a c := by
  refine ⟨M.trans a b c hab.1 hbc.1, ?_⟩
  intro heq
  have hba : M.const b a := by simpa [heq] using hbc.1
  have := M.antisym a b hab.1 hba
  exact hab.2 this

/-- A list in which each successive entry strictly constitutes the previous one. -/
def StrictlyDesc : List S → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => M.sConst b a ∧ StrictlyDesc (b :: t)

theorem later_sConst {a : S} {d : List S} (h : M.StrictlyDesc (a :: d)) {x : S}
    (hx : x ∈ d) : M.sConst x a := by
  induction d generalizing a x with
  | nil => simp at hx
  | cons b t ih =>
    have h' : M.sConst b a ∧ M.StrictlyDesc (b :: t) := by
      simpa [StrictlyDesc] using h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'.1
    · exact M.sConst_trans (ih h'.2 hx) h'.1

theorem desc_nodup {d : List S} (h : M.StrictlyDesc d) : d.Nodup := by
  induction d with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      have h' : M.sConst b a ∧ M.StrictlyDesc (b :: t) := by
        simpa [StrictlyDesc] using h
      have ht := ih h'.2
      refine List.nodup_cons.mpr ⟨?_, ht⟩
      intro ha
      have := M.later_sConst h ha
      exact M.sConst_irrefl a this

theorem exists_split {a : S} {l : List S} (h : a ∈ l) : ∃ s r, l = s ++ a :: r := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp at h
    rcases h with rfl | h
    · exact ⟨[], t, rfl⟩
    · obtain ⟨s, r, rfl⟩ := ih h
      exact ⟨b :: s, r, rfl⟩

theorem nodup_subset_length {d l : List S} (hd : d.Nodup) (hmem : ∀ x ∈ d, x ∈ l) :
    d.length ≤ l.length := by
  induction d generalizing l with
  | nil => simp
  | cons a t ih =>
    have hnd := List.nodup_cons.mp hd
    have ha : a ∈ l := hmem a (by simp)
    obtain ⟨s, r, rfl⟩ := exists_split ha
    have hmem' : ∀ x ∈ t, x ∈ s ++ r := by
      intro x hx
      have hxmem : x ∈ s ++ a :: r := hmem x (by simp [hx])
      have hne : x ≠ a := by
        intro heq
        exact hnd.1 (by simpa [heq] using hx)
      simp [List.mem_append] at hxmem ⊢
      rcases hxmem with hxmem | rfl | hxmem
      · exact Or.inl hxmem
      · exact (hne rfl).elim
      · exact Or.inr hxmem
    have ih' := ih hnd.2 hmem'
    simp [List.length_append] at ih' ⊢
    omega

theorem desc_length_le {d l : List S} (hd : M.StrictlyDesc d) (hmem : ∀ x ∈ d, x ∈ l) :
    d.length ≤ l.length :=
  nodup_subset_length (M.desc_nodup hd) hmem

theorem strictDesc_snoc {d : List S} (hd : M.StrictlyDesc d) (hne : d ≠ []) {y : S}
    (hy : M.sConst y (d.getLast hne)) : M.StrictlyDesc (d ++ [y]) := by
  induction d with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      simp [StrictlyDesc, List.getLast] at hd hy ⊢
      exact hy
    | cons b t =>
      have h' : M.sConst b a ∧ M.StrictlyDesc (b :: t) := by
        simpa [StrictlyDesc] using hd
      have hlast : (a :: b :: t).getLast (by simp) = (b :: t).getLast (by simp) := by
        simp [List.getLast]
      refine ⟨h'.1, ?_⟩
      have hy' : M.sConst y ((b :: t).getLast (by simp)) := by
        simpa [hlast] using hy
      simpa using ih h'.2 (by simp) hy'

theorem exists_max_bounded (N : Nat) (P : Nat → Prop) (h0 : ∃ n, P n)
    (hB : ∀ n, P n → n ≤ N) : ∃ n, P n ∧ ∀ m, P m → m ≤ n := by
  revert hB
  induction N with
  | zero =>
    intro hB
    obtain ⟨n, hn⟩ := h0
    have hn0 : n = 0 := by
      have := hB n hn
      omega
    refine ⟨0, ?_, ?_⟩
    · simpa [hn0] using hn
    · intro m hm
      have := hB m hm
      omega
  | succ N ih =>
    intro hB
    classical
    by_cases hP : P (N + 1)
    · exact ⟨N + 1, hP, fun m hm => hB m hm⟩
    · have hB' : ∀ n, P n → n ≤ N := by
        intro n hn
        have hnle := hB n hn
        have hne : n ≠ N + 1 := by
          intro heq
          apply hP
          simpa [heq] using hn
        omega
      exact ih hB'

theorem exists_strict_min (x : S) (p : S → Prop) (hp : p x) :
    ∃ m, M.const m x ∧ p m ∧ ∀ y, M.sConst y m → ¬ p y := by
  obtain ⟨l, hl⟩ := M.finite_const x
  have hx : x ∈ l := (hl x).mp (M.reflex x)
  let P : Nat → Prop := fun n =>
    ∃ d : List S, M.StrictlyDesc d ∧ d ≠ [] ∧ d.length = n ∧ ∀ z ∈ d, p z ∧ z ∈ l
  have h0 : ∃ n, P n := by
    refine ⟨1, ⟨[x], ?_, ?_, ?_, ?_⟩⟩
    · simp [StrictlyDesc]
    · simp
    · simp
    · intro z hz
      simp at hz
      subst hz
      exact ⟨hp, hx⟩
  have hB : ∀ n, P n → n ≤ l.length := by
    intro n ⟨d, hd, hne, hlen, hmem⟩
    have : d.length ≤ l.length :=
      M.desc_length_le hd (fun z hz => (hmem z hz).2)
    omega
  obtain ⟨n, ⟨d, hd, hne, hlen, hmem⟩, hmax⟩ := exists_max_bounded l.length P h0 hB
  let m := d.getLast hne
  have hm_mem : m ∈ d := List.getLast_mem hne
  have hm_p : p m := (hmem m hm_mem).1
  have hm_in : m ∈ l := (hmem m hm_mem).2
  have hm_const : M.const m x := (hl m).mpr hm_in
  refine ⟨m, hm_const, hm_p, ?_⟩
  intro y hy hp
  have hy_in : y ∈ l := (hl y).mp (M.trans y m x hy.1 hm_const)
  have hdesc : M.StrictlyDesc (d ++ [y]) := M.strictDesc_snoc hd hne hy
  have hlen' : (d ++ [y]).length = n + 1 := by simp [hlen]
  have hmem' : ∀ z ∈ d ++ [y], p z ∧ z ∈ l := by
    intro z hz
    simp at hz
    rcases hz with hz | rfl
    · exact hmem z hz
    · exact ⟨hp, hy_in⟩
  have hP : P (n + 1) := ⟨d ++ [y], hdesc, by simp, hlen', hmem'⟩
  have := hmax (n + 1) hP
  omega

theorem no_self_factor {t : Tree S} {x : S}
    (ht : M.toSiumatgwoon.eval t = some x) (hv : x ∈ t.leaves) (hn : t.Nontrivial) :
    False := by
  obtain ⟨N, hN⟩ := M.finite_comp x
  suffices ∀ k, ∃ t', M.toSiumatgwoon.eval t' = some x ∧ x ∈ t'.leaves ∧ t'.Nontrivial ∧
      t'.length ≥ t.length + k by
    obtain ⟨t', ht', -, -, hge⟩ := this (N + 1)
    have hle := hN t' ht'
    have hpos := t.length_pos
    omega
  intro k
  induction k with
  | zero =>
    exact ⟨t, ht, hv, hn, by omega⟩
  | succ k ih =>
    obtain ⟨t', ht', hv', hn', hge⟩ := ih
    obtain ⟨z, hz⟩ := Zip.exists_zip_of_mem hv'
    have ztop : z ≠ Zip.top := by
      intro hz'
      subst hz'
      simp [Zip.plug] at hz
      subst hz
      simp [Tree.Nontrivial] at hn'
    have hlen := Siumatgwoon.length_plug z x t'
    have heval :=
      @Siumatgwoon.eval_plug S M.toSiumatgwoon z x x t' (by simpa [hz] using ht') ht'
    have hmem := Zip.mem_leaves_plug z t' hv'
    have hnt : (z.plug t').Nontrivial := by
      cases z with
      | top => exact (ztop rfl).elim
      | left _ _ => simp [Zip.plug, Tree.Nontrivial]
      | right _ _ => simp [Zip.plug, Tree.Nontrivial]
    refine ⟨z.plug t', heval, hmem, hnt, ?_⟩
    have hbase : t'.length ≥ 2 := t'.nontrivial_length hn'
    -- length (plug z t') = length t' + length t' - 1
    have : (z.plug t').length = t'.length + t'.length - 1 := by
      simpa [hz] using hlen
    omega

theorem self_not_leaf {t : Tree S} {x : S}
    (ht : M.toSiumatgwoon.IsDecomp t x) (hn : t.Nontrivial) : x ∉ t.leaves := by
  intro hv
  exact M.no_self_factor ht hv hn

end Simple
