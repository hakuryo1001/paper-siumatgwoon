import LeanSiumatgwoon.Free
import LeanSiumatgwoon.Synonym

/-!
Finite structures witnessing the negative claims.
-/

namespace ExTwo

inductive G where
  | a | b | c | d | e | p | x
  deriving DecidableEq

@[simp] def cmp : G → G → Option G
  | .d, .e => some .p
  | .a, .b => some .x
  | .p, .c => some .x
  | _, _ => none

@[simp] def le : G → G → Bool
  | u, v => u == v ||
      ((u == .d || u == .e) && v == .p) ||
      ((u == .a || u == .b || u == .c || u == .d || u == .e || u == .p) && v == .x)

def consts : G → List G
  | .a => [.a]
  | .b => [.b]
  | .c => [.c]
  | .d => [.d]
  | .e => [.e]
  | .p => [.d, .e, .p]
  | .x => [.a, .b, .c, .d, .e, .p, .x]

def base : Siumatgwoon G where
  comp := cmp
  const u v := le u v = true
  reflex := by intro u; cases u <;> simp
  trans := by intro u v w h1 h2; cases u <;> cases v <;> cases w <;> simp_all
  comp_const := by intro u v w h; cases u <;> cases v <;> simp_all

theorem cmp_not_atomic {u a b : G}
    (hu : u = .a ∨ u = .b ∨ u = .c ∨ u = .d ∨ u = .e) : cmp a b ≠ some u := by
  intro h
  cases a <;> cases b <;> simp [cmp] at h
  all_goals
    rcases hu with rfl | rfl | rfl | rfl | rfl
    all_goals cases h

theorem atomic_tree {t : Tree G} {u : G} (hu : ∀ a b, cmp a b ≠ some u)
    (h : base.eval t = some u) : t = .leaf u := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    rfl
  | node l r =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b _ _
      exact (hu a b h).elim
    · simp at h

theorem eval_p {t : Tree G} (h : base.eval t = some .p) :
    t = .leaf .p ∨ t = .node (.leaf .d) (.leaf .e) := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node l r =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      have hab : a = .d ∧ b = .e := by
        cases a <;> cases b <;> try exact ⟨rfl, rfl⟩
        all_goals exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩
      have hl := atomic_tree (fun _ _ => cmp_not_atomic (u := .d) (by decide)) hL
      have hr := atomic_tree (fun _ _ => cmp_not_atomic (u := .e) (by decide)) hR
      subst hl
      subst hr
      exact Or.inr rfl
    · simp at h

def longx : Tree G := .node (.node (.leaf .d) (.leaf .e)) (.leaf .c)
def midx : Tree G := .node (.leaf .p) (.leaf .c)
def shortx : Tree G := .node (.leaf .a) (.leaf .b)

theorem eval_x {t : Tree G} (h : base.eval t = some .x) :
    t = .leaf .x ∨ t = shortx ∨ t = midx ∨ t = longx := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node l r =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      have hab : (a = .a ∧ b = .b) ∨ (a = .p ∧ b = .c) := by
        cases a <;> cases b <;> first
          | exact Or.inl ⟨rfl, rfl⟩
          | exact Or.inr ⟨rfl, rfl⟩
          | exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hl := atomic_tree (fun _ _ => cmp_not_atomic (u := .a) (by decide)) hL
        have hr := atomic_tree (fun _ _ => cmp_not_atomic (u := .b) (by decide)) hR
        subst hl
        subst hr
        exact Or.inr (Or.inl rfl)
      · have hr := atomic_tree (fun _ _ => cmp_not_atomic (u := .c) (by decide)) hR
        subst hr
        rcases eval_p hL with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · simp at h

def simple : Simple G where
  toSiumatgwoon := base
  antisym := by
    intro u v h1 h2
    cases u <;> cases v <;> first
      | rfl
      | (dsimp [base] at h1 h2; simp [le] at h1 h2)
  finite_comp := by
    intro u
    refine ⟨3, ?_⟩
    intro t h
    cases u
    · have := atomic_tree (fun _ _ => cmp_not_atomic (u := .a) (by decide)) h
      simp [this, Tree.length_leaf]
    · have := atomic_tree (fun _ _ => cmp_not_atomic (u := .b) (by decide)) h
      simp [this, Tree.length_leaf]
    · have := atomic_tree (fun _ _ => cmp_not_atomic (u := .c) (by decide)) h
      simp [this, Tree.length_leaf]
    · have := atomic_tree (fun _ _ => cmp_not_atomic (u := .d) (by decide)) h
      simp [this, Tree.length_leaf]
    · have := atomic_tree (fun _ _ => cmp_not_atomic (u := .e) (by decide)) h
      simp [this, Tree.length_leaf]
    · rcases eval_p h with rfl | rfl <;> simp
    · rcases eval_x h with rfl | rfl | rfl | rfl <;> simp [longx, midx, shortx]
  finite_const := by
    intro u
    refine ⟨consts u, ?_⟩
    intro y
    cases u <;> cases y <;> simp [base, le, consts]
  unique_longest := by
    intro u
    cases u
    · exact ⟨.leaf .a, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_not_atomic (u := .a) (by decide)) h],
        fun t h hlen => by
          simpa [atomic_tree (fun _ _ => cmp_not_atomic (u := .a) (by decide)) h]⟩
    · exact ⟨.leaf .b, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_not_atomic (u := .b) (by decide)) h],
        fun t h _ => by
          simpa [atomic_tree (fun _ _ => cmp_not_atomic (u := .b) (by decide)) h]⟩
    · exact ⟨.leaf .c, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_not_atomic (u := .c) (by decide)) h],
        fun t h _ => by
          simpa [atomic_tree (fun _ _ => cmp_not_atomic (u := .c) (by decide)) h]⟩
    · exact ⟨.leaf .d, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_not_atomic (u := .d) (by decide)) h],
        fun t h _ => by
          simpa [atomic_tree (fun _ _ => cmp_not_atomic (u := .d) (by decide)) h]⟩
    · exact ⟨.leaf .e, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_not_atomic (u := .e) (by decide)) h],
        fun t h _ => by
          simpa [atomic_tree (fun _ _ => cmp_not_atomic (u := .e) (by decide)) h]⟩
    · refine ⟨.node (.leaf .d) (.leaf .e), ?_, ?_, ?_⟩
      · rw [base.eval_node (base.eval_leaf .d) (base.eval_leaf .e)]
        rfl
      · intro t h
        rcases eval_p h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
      · intro t h hlen
        rcases eval_p h with rfl | rfl
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · rfl
    · refine ⟨longx, ?_, ?_, ?_⟩
      · rw [longx, base.eval_node (base.eval_node (base.eval_leaf .d) (base.eval_leaf .e))
          (base.eval_leaf .c)]
        rfl
      · intro t h
        rcases eval_x h with rfl | rfl | rfl | rfl <;> simp [longx, midx, shortx]
      · intro t h hlen
        rcases eval_x h with rfl | rfl | rfl | rfl
        · simp [longx] at hlen
        · simp [longx, shortx] at hlen
        · simp [longx, midx] at hlen
        · rfl

theorem a_elemental : simple.IsElemental .a := by
  intro t ht hn
  have := atomic_tree (fun _ _ => cmp_not_atomic (u := .a) (by decide)) ht
  simp [this, Tree.Nontrivial] at hn

theorem b_elemental : simple.IsElemental .b := by
  intro t ht hn
  have := atomic_tree (fun _ _ => cmp_not_atomic (u := .b) (by decide)) ht
  simp [this, Tree.Nontrivial] at hn

theorem c_elemental : simple.IsElemental .c := by
  intro t ht hn
  have := atomic_tree (fun _ _ => cmp_not_atomic (u := .c) (by decide)) ht
  simp [this, Tree.Nontrivial] at hn

theorem d_elemental : simple.IsElemental .d := by
  intro t ht hn
  have := atomic_tree (fun _ _ => cmp_not_atomic (u := .d) (by decide)) ht
  simp [this, Tree.Nontrivial] at hn

theorem e_elemental : simple.IsElemental .e := by
  intro t ht hn
  have := atomic_tree (fun _ _ => cmp_not_atomic (u := .e) (by decide)) ht
  simp [this, Tree.Nontrivial] at hn

end ExTwo

/-- Two decompositions into elementals, of different shapes. -/
example : ∃ (t₁ t₂ : Tree ExTwo.G),
    ExTwo.simple.toSiumatgwoon.IsDecomp t₁ .x ∧
    ExTwo.simple.toSiumatgwoon.IsDecomp t₂ .x ∧
    (∀ v ∈ t₁.leaves, ExTwo.simple.IsElemental v) ∧
    (∀ v ∈ t₂.leaves, ExTwo.simple.IsElemental v) ∧ t₁ ≠ t₂ := by
  refine ⟨ExTwo.shortx, ExTwo.longx, ?_, ?_, ?_, ?_, ?_⟩
  · show ExTwo.base.eval ExTwo.shortx = some .x
    rw [ExTwo.shortx, ExTwo.base.eval_node (ExTwo.base.eval_leaf .a) (ExTwo.base.eval_leaf .b)]
    rfl
  · show ExTwo.base.eval ExTwo.longx = some .x
    rw [ExTwo.longx, ExTwo.base.eval_node
      (ExTwo.base.eval_node (ExTwo.base.eval_leaf .d) (ExTwo.base.eval_leaf .e))
      (ExTwo.base.eval_leaf .c)]
    rfl
  · intro v hv
    simp [ExTwo.shortx] at hv
    rcases hv with rfl | rfl
    · exact ExTwo.a_elemental
    · exact ExTwo.b_elemental
  · intro v hv
    simp [ExTwo.longx] at hv
    rcases hv with rfl | rfl | rfl
    · exact ExTwo.d_elemental
    · exact ExTwo.e_elemental
    · exact ExTwo.c_elemental
  · intro heq
    have := congrArg Tree.length heq
    simp [ExTwo.shortx, ExTwo.longx, Tree.length_node, Tree.length_leaf] at this

namespace ExJoin

/-- 木 and 口, with incomparable upper bounds 杏 and 呆. -/
inductive J where
  | wood | mouth | xing | dai
  deriving DecidableEq

@[simp] def cmp : J → J → Option J
  | .wood, .mouth => some .xing
  | .mouth, .wood => some .dai
  | _, _ => none

@[simp] def le : J → J → Bool
  | u, v => u == v ||
      ((u == .wood || u == .mouth) && (v == .xing || v == .dai))

def consts : J → List J
  | .wood => [.wood]
  | .mouth => [.mouth]
  | .xing => [.wood, .mouth, .xing]
  | .dai => [.wood, .mouth, .dai]

def base : Siumatgwoon J where
  comp := cmp
  const u v := le u v = true
  reflex := by intro u; cases u <;> simp
  trans := by intro u v w h1 h2; cases u <;> cases v <;> cases w <;> simp_all [le]
  comp_const := by intro u v w h; cases u <;> cases v <;> simp_all [cmp, le]

theorem cmp_atomic {u a b : J} (hu : u = .wood ∨ u = .mouth) : cmp a b ≠ some u := by
  intro h
  cases a <;> cases b <;> simp [cmp] at h
  all_goals
    rcases hu with rfl | rfl
    all_goals cases h

theorem atomic_tree {t : Tree J} {u : J} (hu : ∀ a b, cmp a b ≠ some u)
    (h : base.eval t = some u) : t = .leaf u := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b _ _
      exact (hu a b h).elim
    · simp at h

theorem eval_xing {t : Tree J} (h : base.eval t = some .xing) :
    t = .leaf .xing ∨ t = .node (.leaf .wood) (.leaf .mouth) := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      have hab : a = .wood ∧ b = .mouth := by
        cases a <;> cases b <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩
      have hl := atomic_tree (fun _ _ => cmp_atomic (u := .wood) (by decide)) hL
      have hr := atomic_tree (fun _ _ => cmp_atomic (u := .mouth) (by decide)) hR
      subst hl
      subst hr
      exact Or.inr rfl
    · simp at h

theorem eval_dai {t : Tree J} (h : base.eval t = some .dai) :
    t = .leaf .dai ∨ t = .node (.leaf .mouth) (.leaf .wood) := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      have hab : a = .mouth ∧ b = .wood := by
        cases a <;> cases b <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩
      have hl := atomic_tree (fun _ _ => cmp_atomic (u := .mouth) (by decide)) hL
      have hr := atomic_tree (fun _ _ => cmp_atomic (u := .wood) (by decide)) hR
      subst hl
      subst hr
      exact Or.inr rfl
    · simp at h

def simple : Simple J where
  toSiumatgwoon := base
  antisym := by
    intro u v h1 h2
    cases u <;> cases v <;> first
      | rfl
      | (dsimp [base] at h1 h2; simp [le] at h1 h2)
  finite_comp := by
    intro u
    refine ⟨2, ?_⟩
    intro t h
    cases u
    · have := atomic_tree (fun _ _ => cmp_atomic (u := .wood) (by decide)) h
      simp [this, Tree.length_leaf]
    · have := atomic_tree (fun _ _ => cmp_atomic (u := .mouth) (by decide)) h
      simp [this, Tree.length_leaf]
    · rcases eval_xing h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
    · rcases eval_dai h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
  finite_const := by
    intro u
    refine ⟨consts u, ?_⟩
    intro y
    cases u <;> cases y <;> simp [base, le, consts]
  unique_longest := by
    intro u
    cases u
    · exact ⟨.leaf .wood, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .wood) (by decide)) h, Tree.length_leaf],
        fun t h _ => by
          simpa [atomic_tree (fun _ _ => cmp_atomic (u := .wood) (by decide)) h]⟩
    · exact ⟨.leaf .mouth, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .mouth) (by decide)) h, Tree.length_leaf],
        fun t h _ => by
          simpa [atomic_tree (fun _ _ => cmp_atomic (u := .mouth) (by decide)) h]⟩
    · refine ⟨.node (.leaf .wood) (.leaf .mouth), ?_, ?_, ?_⟩
      · rw [base.eval_node (base.eval_leaf .wood) (base.eval_leaf .mouth)]; rfl
      · intro t h
        rcases eval_xing h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
      · intro t h hlen
        rcases eval_xing h with rfl | rfl
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · rfl
    · refine ⟨.node (.leaf .mouth) (.leaf .wood), ?_, ?_, ?_⟩
      · rw [base.eval_node (base.eval_leaf .mouth) (base.eval_leaf .wood)]; rfl
      · intro t h
        rcases eval_dai h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
      · intro t h hlen
        rcases eval_dai h with rfl | rfl
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · rfl

end ExJoin

/-- 木 and 口 have upper bounds and no join. -/
example : ¬ ∃ z, ExJoin.simple.IsLub z .wood .mouth := by
  intro ⟨z, hw, hm, hleast⟩
  cases z
  · change ExJoin.le .mouth .wood = true at hm
    simp [ExJoin.le] at hm
  · change ExJoin.le .wood .mouth = true at hw
    simp [ExJoin.le] at hw
  · have hwd : ExJoin.simple.const .wood .dai := by
      change ExJoin.le .wood .dai = true
      simp [ExJoin.le]
    have hmd : ExJoin.simple.const .mouth .dai := by
      change ExJoin.le .mouth .dai = true
      simp [ExJoin.le]
    have := hleast .dai hwd hmd
    change ExJoin.le .xing .dai = true at this
    simp [ExJoin.le] at this
  · have hwx : ExJoin.simple.const .wood .xing := by
      change ExJoin.le .wood .xing = true
      simp [ExJoin.le]
    have hmx : ExJoin.simple.const .mouth .xing := by
      change ExJoin.le .mouth .xing = true
      simp [ExJoin.le]
    have := hleast .xing hwx hmx
    change ExJoin.le .dai .xing = true at this
    simp [ExJoin.le] at this

namespace ExHai

/-- 日 constitutes 明, and 明 is not in the 系 of 日. -/
inductive H where
  | sun | moon | ming
  deriving DecidableEq

@[simp] def cmp : H → H → Option H
  | .sun, .moon => some .ming
  | _, _ => none

@[simp] def le : H → H → Bool
  | u, v => u == v || ((u == .sun || u == .moon) && v == .ming)

def consts : H → List H
  | .sun => [.sun]
  | .moon => [.moon]
  | .ming => [.sun, .moon, .ming]

def base : Siumatgwoon H where
  comp := cmp
  const u v := le u v = true
  reflex := by intro u; cases u <;> simp
  trans := by intro u v w h1 h2; cases u <;> cases v <;> cases w <;> simp_all [le]
  comp_const := by intro u v w h; cases u <;> cases v <;> simp_all [cmp, le]

theorem cmp_atomic {u a b : H} (hu : u = .sun ∨ u = .moon) : cmp a b ≠ some u := by
  intro h
  cases a <;> cases b <;> simp [cmp] at h
  all_goals
    rcases hu with rfl | rfl
    all_goals cases h

theorem atomic_tree {t : Tree H} {u : H} (hu : ∀ a b, cmp a b ≠ some u)
    (h : base.eval t = some u) : t = .leaf u := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b _ _
      exact (hu a b h).elim
    · simp at h

theorem eval_ming {t : Tree H} (h : base.eval t = some .ming) :
    t = .leaf .ming ∨ t = .node (.leaf .sun) (.leaf .moon) := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      have hab : a = .sun ∧ b = .moon := by
        cases a <;> cases b <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩
      have hl := atomic_tree (fun _ _ => cmp_atomic (u := .sun) (by decide)) hL
      have hr := atomic_tree (fun _ _ => cmp_atomic (u := .moon) (by decide)) hR
      subst hl
      subst hr
      exact Or.inr rfl
    · simp at h

def simple : Simple H where
  toSiumatgwoon := base
  antisym := by
    intro u v h1 h2
    cases u <;> cases v <;> first
      | rfl
      | (dsimp [base] at h1 h2; simp [le] at h1 h2)
  finite_comp := by
    intro u
    refine ⟨2, ?_⟩
    intro t h
    cases u
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .sun) (by decide)) h, Tree.length_leaf]
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .moon) (by decide)) h, Tree.length_leaf]
    · rcases eval_ming h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
  finite_const := by
    intro u
    refine ⟨consts u, ?_⟩
    intro y
    cases u <;> cases y <;> simp [base, le, consts]
  unique_longest := by
    intro u
    cases u
    · exact ⟨.leaf .sun, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .sun) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .sun) (by decide)) h]⟩
    · exact ⟨.leaf .moon, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .moon) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .moon) (by decide)) h]⟩
    · refine ⟨.node (.leaf .sun) (.leaf .moon), ?_, ?_, ?_⟩
      · rw [base.eval_node (base.eval_leaf .sun) (base.eval_leaf .moon)]; rfl
      · intro t h
        rcases eval_ming h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
      · intro t h hlen
        rcases eval_ming h with rfl | rfl
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · rfl

end ExHai

/-- Constitution does not push 系 sets forward: 明 is in its own 系 and not in the 系 of 日. -/
example : ExHai.simple.const .sun .ming ∧
    ¬ (∀ s, ExHai.simple.Hai .ming s → ExHai.simple.Hai .sun s) := by
  refine ⟨?_, ?_⟩
  · change ExHai.le .sun .ming = true
    simp [ExHai.le]
  · intro h
    have hsun := h .ming (ExHai.simple.hai_self .ming)
    have heval : ExHai.base.eval (.node (.leaf .sun) (.leaf .moon)) = some .ming := by
      rw [ExHai.base.eval_node (ExHai.base.eval_leaf .sun) (ExHai.base.eval_leaf .moon)]
      rfl
    exact hsun.2 _ heval (by simp [Tree.Nontrivial]) (by simp)

namespace ExCloud

/-- An atomic head whose 系 contains a compound, and whose emergence gap is nonempty. -/
inductive C where
  | water | rain | yun | cloud
  deriving DecidableEq

@[simp] def cmp : C → C → Option C
  | .rain, .yun => some .cloud
  | _, _ => none

@[simp] def le : C → C → Bool
  | u, v => u == v || ((u == .water || u == .rain || u == .yun) && v == .cloud)

def consts : C → List C
  | .water => [.water]
  | .rain => [.rain]
  | .yun => [.yun]
  | .cloud => [.water, .rain, .yun, .cloud]

def base : Siumatgwoon C where
  comp := cmp
  const u v := le u v = true
  reflex := by intro u; cases u <;> simp
  trans := by intro u v w h1 h2; cases u <;> cases v <;> cases w <;> simp_all [le]
  comp_const := by intro u v w h; cases u <;> cases v <;> simp_all [cmp, le]

theorem cmp_atomic {u a b : C} (hu : u = .water ∨ u = .rain ∨ u = .yun) : cmp a b ≠ some u := by
  intro h
  cases a <;> cases b <;> simp [cmp] at h
  all_goals
    rcases hu with rfl | rfl | rfl
    all_goals cases h

theorem atomic_tree {t : Tree C} {u : C} (hu : ∀ a b, cmp a b ≠ some u)
    (h : base.eval t = some u) : t = .leaf u := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b _ _
      exact (hu a b h).elim
    · simp at h

theorem eval_cloud {t : Tree C} (h : base.eval t = some .cloud) :
    t = .leaf .cloud ∨ t = .node (.leaf .rain) (.leaf .yun) := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      have hab : a = .rain ∧ b = .yun := by
        cases a <;> cases b <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩
      have hl := atomic_tree (fun _ _ => cmp_atomic (u := .rain) (by decide)) hL
      have hr := atomic_tree (fun _ _ => cmp_atomic (u := .yun) (by decide)) hR
      subst hl
      subst hr
      exact Or.inr rfl
    · simp at h

def simple : Simple C where
  toSiumatgwoon := base
  antisym := by
    intro u v h1 h2
    cases u <;> cases v <;> first
      | rfl
      | (dsimp [base] at h1 h2; simp [le] at h1 h2)
  finite_comp := by
    intro u
    refine ⟨2, ?_⟩
    intro t h
    cases u
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .water) (by decide)) h, Tree.length_leaf]
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .rain) (by decide)) h, Tree.length_leaf]
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .yun) (by decide)) h, Tree.length_leaf]
    · rcases eval_cloud h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
  finite_const := by
    intro u
    refine ⟨consts u, ?_⟩
    intro y
    cases u <;> cases y <;> simp [base, le, consts]
  unique_longest := by
    intro u
    cases u
    · exact ⟨.leaf .water, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .water) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .water) (by decide)) h]⟩
    · exact ⟨.leaf .rain, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .rain) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .rain) (by decide)) h]⟩
    · exact ⟨.leaf .yun, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .yun) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .yun) (by decide)) h]⟩
    · refine ⟨.node (.leaf .rain) (.leaf .yun), ?_, ?_, ?_⟩
      · rw [base.eval_node (base.eval_leaf .rain) (base.eval_leaf .yun)]; rfl
      · intro t h
        rcases eval_cloud h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
      · intro t h hlen
        rcases eval_cloud h with rfl | rfl
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · rfl

theorem water_elemental : simple.IsElemental .water := by
  intro t ht hn
  simp [atomic_tree (fun _ _ => cmp_atomic (u := .water) (by decide)) ht, Tree.Nontrivial] at hn

theorem cloud_compound : ¬ simple.IsElemental .cloud := by
  intro he
  have heval : base.eval (.node (.leaf .rain) (.leaf .yun)) = some .cloud := by
    rw [base.eval_node (base.eval_leaf .rain) (base.eval_leaf .yun)]; rfl
  exact he _ heval (by simp [Tree.Nontrivial])

theorem water_not_factor : ¬ simple.Factor .water .cloud := by
  intro ⟨t, ht, hv⟩
  rcases eval_cloud ht with rfl | rfl
  · simp at hv
  · simp at hv

end ExCloud

/-- A compound lies in the 系 of an atomic that does not factor it. -/
example : ExCloud.simple.IsAtomic .water ∧ ¬ ExCloud.simple.IsElemental .cloud ∧
    ExCloud.simple.Hai .water .cloud := by
  refine ⟨?_, ExCloud.cloud_compound, ?_⟩
  · intro y hy
    change ExCloud.le y .water = true at hy
    cases y <;> first
      | rfl
      | simp [ExCloud.le] at hy
  · refine ⟨?_, ?_⟩
    · change ExCloud.le .water .cloud = true
      simp [ExCloud.le]
    · intro t ht hn hv
      rcases ExCloud.eval_cloud ht with rfl | rfl
      · simp [Tree.Nontrivial] at hn
      · simp at hv

/-- The elementals are exactly the atomics, while some emergence gap is nonempty. -/
example : (∀ e, ExCloud.simple.IsElemental e → ExCloud.simple.IsAtomic e) ∧
    ∃ x s, ExCloud.simple.Em x s := by
  refine ⟨?_, .water, .cloud, ?_, ExCloud.water_not_factor⟩
  · intro e he
    cases e
    · intro y hy
      change ExCloud.le y .water = true at hy
      cases y <;> first | rfl | simp [ExCloud.le] at hy
    · intro y hy
      change ExCloud.le y .rain = true at hy
      cases y <;> first | rfl | simp [ExCloud.le] at hy
    · intro y hy
      change ExCloud.le y .yun = true at hy
      cases y <;> first | rfl | simp [ExCloud.le] at hy
    · exact (ExCloud.cloud_compound he).elim
  · change ExCloud.le .water .cloud = true
    simp [ExCloud.le]

namespace ExIter

/-- `b` emerges from atomic `a`, and `c = a * a` is constituted by `b` without `b` factoring it. -/
inductive I where
  | a | b | c
  deriving DecidableEq

@[simp] def cmp : I → I → Option I
  | .a, .a => some .c
  | _, _ => none

@[simp] def le : I → I → Bool
  | u, v => u == v || (u == .a && (v == .b || v == .c)) || (u == .b && v == .c)

def consts : I → List I
  | .a => [.a]
  | .b => [.a, .b]
  | .c => [.a, .b, .c]

def base : Siumatgwoon I where
  comp := cmp
  const u v := le u v = true
  reflex := by intro u; cases u <;> simp
  trans := by intro u v w h1 h2; cases u <;> cases v <;> cases w <;> simp_all [le]
  comp_const := by intro u v w h; cases u <;> cases v <;> simp_all [cmp, le]

theorem cmp_atomic {u a b : I} (hu : u = .a ∨ u = .b) : cmp a b ≠ some u := by
  intro h
  cases a <;> cases b <;> simp [cmp] at h
  all_goals
    rcases hu with rfl | rfl
    all_goals cases h

theorem atomic_tree {t : Tree I} {u : I} (hu : ∀ a b, cmp a b ≠ some u)
    (h : base.eval t = some u) : t = .leaf u := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b _ _
      exact (hu a b h).elim
    · simp at h

theorem eval_c {t : Tree I} (h : base.eval t = some .c) :
    t = .leaf .c ∨ t = .node (.leaf .a) (.leaf .a) := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i x y hL hR
      have hab : x = .a ∧ y = .a := by
        cases x <;> cases y <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩
      have hl := atomic_tree (fun _ _ => cmp_atomic (u := .a) (by decide)) hL
      have hr := atomic_tree (fun _ _ => cmp_atomic (u := .a) (by decide)) hR
      subst hl
      subst hr
      exact Or.inr rfl
    · simp at h

def simple : Simple I where
  toSiumatgwoon := base
  antisym := by
    intro u v h1 h2
    cases u <;> cases v <;> first
      | rfl
      | (dsimp [base] at h1 h2; simp [le] at h1 h2)
  finite_comp := by
    intro u
    refine ⟨2, ?_⟩
    intro t h
    cases u
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .a) (by decide)) h, Tree.length_leaf]
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .b) (by decide)) h, Tree.length_leaf]
    · rcases eval_c h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
  finite_const := by
    intro u
    refine ⟨consts u, ?_⟩
    intro y
    cases u <;> cases y <;> simp [base, le, consts]
  unique_longest := by
    intro u
    cases u
    · exact ⟨.leaf .a, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .a) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .a) (by decide)) h]⟩
    · exact ⟨.leaf .b, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .b) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .b) (by decide)) h]⟩
    · refine ⟨.node (.leaf .a) (.leaf .a), ?_, ?_, ?_⟩
      · rw [base.eval_node (base.eval_leaf .a) (base.eval_leaf .a)]; rfl
      · intro t h
        rcases eval_c h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
      · intro t h hlen
        rcases eval_c h with rfl | rfl
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · rfl

theorem b_elemental : simple.IsElemental .b := by
  intro t ht hn
  simp [atomic_tree (fun _ _ => cmp_atomic (u := .b) (by decide)) ht, Tree.Nontrivial] at hn

end ExIter

/-- The iterated 系 of `a` properly contains the 系 of `a`. -/
example : ExIter.simple.Hai .a .b ∧ ExIter.simple.Hai .b .c ∧ ¬ ExIter.simple.Hai .a .c := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change ExIter.le .a .b = true; simp [ExIter.le]
    · intro t ht hn hv
      exact ExIter.b_elemental t ht hn
  · refine ⟨?_, ?_⟩
    · change ExIter.le .b .c = true; simp [ExIter.le]
    · intro t ht hn hv
      rcases ExIter.eval_c ht with rfl | rfl
      · simp [Tree.Nontrivial] at hn
      · simp at hv
  · intro h
    have heval : ExIter.base.eval (.node (.leaf .a) (.leaf .a)) = some .c := by
      rw [ExIter.base.eval_node (ExIter.base.eval_leaf .a) (ExIter.base.eval_leaf .a)]; rfl
    exact h.2 _ heval (by simp [Tree.Nontrivial]) (by simp)

namespace ExHeight

inductive R where
  | sun | moon | dish | ming | meng
  deriving DecidableEq

@[simp] def cmp : R → R → Option R
  | .sun, .moon => some .ming
  | .ming, .dish => some .meng
  | _, _ => none

@[simp] def le : R → R → Bool
  | u, v => u == v ||
      ((u == .sun || u == .moon) && (v == .ming || v == .meng)) ||
      ((u == .ming || u == .dish) && v == .meng)

def rk : R → Nat
  | .sun | .moon | .dish => 0
  | .ming => 1
  | .meng => 2

def consts : R → List R
  | .sun => [.sun]
  | .moon => [.moon]
  | .dish => [.dish]
  | .ming => [.sun, .moon, .ming]
  | .meng => [.sun, .moon, .dish, .ming, .meng]

def base : Siumatgwoon R where
  comp := cmp
  const u v := le u v = true
  reflex := by intro u; cases u <;> simp
  trans := by intro u v w h1 h2; cases u <;> cases v <;> cases w <;> simp_all [le]
  comp_const := by intro u v w h; cases u <;> cases v <;> simp_all [cmp, le]

theorem cmp_atomic {u a b : R} (hu : u = .sun ∨ u = .moon ∨ u = .dish) :
    cmp a b ≠ some u := by
  intro h
  cases a <;> cases b <;> simp [cmp] at h
  all_goals
    rcases hu with rfl | rfl | rfl
    all_goals cases h

theorem atomic_tree {t : Tree R} {u : R} (hu : ∀ a b, cmp a b ≠ some u)
    (h : base.eval t = some u) : t = .leaf u := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b _ _
      exact (hu a b h).elim
    · simp at h

theorem eval_ming {t : Tree R} (h : base.eval t = some .ming) :
    t = .leaf .ming ∨ t = .node (.leaf .sun) (.leaf .moon) := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      have hab : a = .sun ∧ b = .moon := by
        cases a <;> cases b <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩
      have hl := atomic_tree (fun _ _ => cmp_atomic (u := .sun) (by decide)) hL
      have hr := atomic_tree (fun _ _ => cmp_atomic (u := .moon) (by decide)) hR
      subst hl
      subst hr
      exact Or.inr rfl
    · simp at h

theorem eval_meng {t : Tree R} (h : base.eval t = some .meng) :
    t = .leaf .meng ∨ t = .node (.leaf .ming) (.leaf .dish) ∨
      t = .node (.node (.leaf .sun) (.leaf .moon)) (.leaf .dish) := by
  cases t with
  | leaf y =>
    simp [Siumatgwoon.eval] at h
    subst h
    exact Or.inl rfl
  | node _ _ =>
    simp only [Siumatgwoon.eval] at h
    split at h
    · rename_i a b hL hR
      have hab : a = .ming ∧ b = .dish := by
        cases a <;> cases b <;> first
          | exact ⟨rfl, rfl⟩
          | exact absurd h (by decide)
      rcases hab with ⟨rfl, rfl⟩
      have hr := atomic_tree (fun _ _ => cmp_atomic (u := .dish) (by decide)) hR
      subst hr
      rcases eval_ming hL with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · simp at h

def simple : Simple R where
  toSiumatgwoon := base
  antisym := by
    intro u v h1 h2
    cases u <;> cases v <;> first
      | rfl
      | (dsimp [base] at h1 h2; simp [le] at h1 h2)
  finite_comp := by
    intro u
    refine ⟨3, ?_⟩
    intro t h
    cases u
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .sun) (by decide)) h, Tree.length_leaf]
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .moon) (by decide)) h, Tree.length_leaf]
    · simp [atomic_tree (fun _ _ => cmp_atomic (u := .dish) (by decide)) h, Tree.length_leaf]
    · rcases eval_ming h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
    · rcases eval_meng h with rfl | rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
  finite_const := by
    intro u
    refine ⟨consts u, ?_⟩
    intro y
    cases u <;> cases y <;> simp [base, le, consts]
  unique_longest := by
    intro u
    cases u
    · exact ⟨.leaf .sun, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .sun) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .sun) (by decide)) h]⟩
    · exact ⟨.leaf .moon, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .moon) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .moon) (by decide)) h]⟩
    · exact ⟨.leaf .dish, by simp [Siumatgwoon.eval], fun t h => by
        simp [atomic_tree (fun _ _ => cmp_atomic (u := .dish) (by decide)) h, Tree.length_leaf],
        fun t h _ => by simpa [atomic_tree (fun _ _ => cmp_atomic (u := .dish) (by decide)) h]⟩
    · refine ⟨.node (.leaf .sun) (.leaf .moon), ?_, ?_, ?_⟩
      · rw [base.eval_node (base.eval_leaf .sun) (base.eval_leaf .moon)]; rfl
      · intro t h
        rcases eval_ming h with rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
      · intro t h hlen
        rcases eval_ming h with rfl | rfl
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · rfl
    · refine ⟨.node (.node (.leaf .sun) (.leaf .moon)) (.leaf .dish), ?_, ?_, ?_⟩
      · rw [base.eval_node (base.eval_node (base.eval_leaf .sun) (base.eval_leaf .moon))
          (base.eval_leaf .dish)]; rfl
      · intro t h
        rcases eval_meng h with rfl | rfl | rfl <;> simp [Tree.length_leaf, Tree.length_node]
      · intro t h hlen
        rcases eval_meng h with rfl | rfl | rfl
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · simp [Tree.length_leaf, Tree.length_node] at hlen
        · rfl

theorem dish_atomic : simple.IsAtomic .dish := by
  intro y hy
  change le y .dish = true at hy
  cases y <;> first | rfl | simp [le] at hy

theorem rk_drop {a b : R} (h : simple.sConst a b) : rk a < rk b := by
  cases a <;> cases b <;> simp [rk]
  all_goals first
    | exact (h.2 rfl).elim
    | decide
    | (dsimp [simple, base] at h; simp [le] at h)

theorem chain_le_rk {x : R} {n : Nat} (h : simple.HasChain x n) : n ≤ rk x := by
  obtain ⟨t, hd, hlen⟩ := h
  induction t generalizing x n with
  | nil =>
    simp at hlen
    omega
  | cons y s ih =>
    have hstep : simple.sConst y x ∧ simple.StrictlyDesc (y :: s) := by
      simpa [Simple.StrictlyDesc] using hd
    have := ih hstep.2 rfl
    have := rk_drop hstep.1
    simp at hlen
    omega

end ExHeight

/-- 皿 is covered by 盟, and the height rises by two. -/
example : ExHeight.simple.Covers .dish .meng ∧
    ExHeight.simple.height .dish + 1 < ExHeight.simple.height .meng := by
  have h0 : ExHeight.simple.height .dish = 0 :=
    (ExHeight.simple.height_eq_zero_iff).mpr ExHeight.dish_atomic
  have hchain : ExHeight.simple.HasChain .meng 2 := by
    refine ⟨[.ming, .sun], ?_, by simp⟩
    simp [Simple.StrictlyDesc]
    constructor
    · constructor
      · change ExHeight.le .ming .meng = true; simp [ExHeight.le]
      · decide
    · constructor
      · constructor
        · change ExHeight.le .sun .ming = true; simp [ExHeight.le]
        · decide
      · trivial
  have hge : 2 ≤ ExHeight.simple.height .meng := (ExHeight.simple.height_spec .meng).2 2 hchain
  have hle : ExHeight.simple.height .meng ≤ 2 :=
    ExHeight.chain_le_rk (ExHeight.simple.height_spec .meng).1
  refine ⟨⟨⟨?_, by decide⟩, ?_⟩, ?_⟩
  · change ExHeight.le .dish .meng = true; simp [ExHeight.le]
  · intro c hc hcm
    cases c with
    | sun =>
      have hcd := hc.1
      change ExHeight.le .dish .sun = true at hcd
      simp [ExHeight.le] at hcd
    | moon =>
      have hcd := hc.1
      change ExHeight.le .dish .moon = true at hcd
      simp [ExHeight.le] at hcd
    | dish => exact (hc.2 rfl).elim
    | ming =>
      have hcd := hc.1
      change ExHeight.le .dish .ming = true at hcd
      simp [ExHeight.le] at hcd
    | meng => exact (hcm.2 rfl).elim
  · omega

namespace ExDelta

inductive D where
  | water | river
  deriving DecidableEq

@[simp] def le : D → D → Bool
  | u, v => u == v || (u == .water && v == .river)

def base : Siumatgwoon D where
  comp _ _ := none
  const u v := le u v = true
  reflex := by intro u; cases u <;> simp
  trans := by intro u v w h1 h2; cases u <;> cases v <;> cases w <;> simp_all [le]
  comp_const := by intro u v w h; simp at h

def simple : Simple D where
  toSiumatgwoon := base
  antisym := by
    intro u v h1 h2
    cases u <;> cases v <;> first
      | rfl
      | (dsimp [base] at h1 h2; simp [le] at h1 h2)
  finite_comp := by
    intro u
    refine ⟨1, ?_⟩
    intro t h
    cases t with
    | leaf _ => simp [Tree.length_leaf]
    | node _ _ =>
      simp only [Siumatgwoon.eval] at h
      split at h <;> cases h
  finite_const := by
    intro u
    refine ⟨if u = .water then [.water] else [.water, .river], ?_⟩
    intro y
    cases u <;> cases y <;> simp [base, le]
  unique_longest := by
    intro u
    refine ⟨.leaf u, by simp [Siumatgwoon.eval], ?_, ?_⟩
    · intro t h
      cases t with
      | leaf _ => simp [Tree.length_leaf]
      | node _ _ =>
        simp only [Siumatgwoon.eval] at h
        split at h <;> cases h
    · intro t h _
      cases t with
      | leaf y =>
        simp [Siumatgwoon.eval] at h
        subst h
        rfl
      | node _ _ =>
        simp only [Siumatgwoon.eval] at h
        split at h <;> cases h

theorem water_elemental : simple.IsElemental .water := by
  intro t ht hn
  cases t with
  | leaf _ => simp [Tree.Nontrivial] at hn
  | node _ _ =>
    simp only [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
    split at ht <;> cases ht

theorem river_elemental : simple.IsElemental .river := by
  intro t ht hn
  cases t with
  | leaf _ => simp [Tree.Nontrivial] at hn
  | node _ _ =>
    simp only [Siumatgwoon.IsDecomp, Siumatgwoon.eval] at ht
    split at ht <;> cases ht

end ExDelta

/-- An elemental constituted by a distinct atomic, so `Δ` does not preserve constitution. -/
example : ExDelta.simple.const .water .river ∧
    ¬ Term.Subterm (ExDelta.simple.delta .water) (ExDelta.simple.delta .river) := by
  refine ⟨?_, ?_⟩
  · change ExDelta.le .water .river = true
    simp [ExDelta.le]
  · intro hsub
    have hw := ExDelta.simple.longest_of_elemental ExDelta.water_elemental
    have hr := ExDelta.simple.longest_of_elemental ExDelta.river_elemental
    have hdw := ExDelta.simple.lift_eq hw (ExDelta.simple.longest_elemental .water)
      (fun v hv => by simp at hv; subst hv; exact ExDelta.water_elemental)
    have hdr := ExDelta.simple.lift_eq hr (ExDelta.simple.longest_elemental .river)
      (fun v hv => by simp at hv; subst hv; exact ExDelta.river_elemental)
    rw [Simple.delta, Simple.delta, hdw, hdr] at hsub
    simp [Simple.lift, Term.Subterm] at hsub
    injection hsub with hsub
    have := congrArg Subtype.val hsub
    cases this

namespace ExCong

inductive K where
  | a | ap | b | c | cp
  deriving DecidableEq

@[simp] def cmp : K → K → Option K
  | .a, .b => some .c
  | .ap, .b => some .cp
  | _, _ => none

@[simp] def le : K → K → Bool
  | u, v => u == v || (u == .a && v == .ap) || (u == .ap && v == .a) ||
      ((u == .a || u == .ap || u == .b) && (v == .c || v == .cp))

def base : Siumatgwoon K where
  comp := cmp
  const u v := le u v = true
  reflex := by intro u; cases u <;> simp
  trans := by intro u v w h1 h2; cases u <;> cases v <;> cases w <;> simp_all [le]
  comp_const := by intro u v w h; cases u <;> cases v <;> simp_all [cmp, le]

end ExCong

/-- Mutual constitution need not respect composition. -/
example : ExCong.base.const .a .ap ∧ ExCong.base.const .ap .a ∧
    ExCong.base.comp .a .b = some .c ∧ ExCong.base.comp .ap .b = some .cp ∧
    ¬ ExCong.base.const .c .cp ∧ ¬ ExCong.base.const .cp .c := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · change ExCong.le .a .ap = true; simp [ExCong.le]
  · change ExCong.le .ap .a = true; simp [ExCong.le]
  · change ¬ ExCong.le .c .cp = true; simp [ExCong.le]
  · change ¬ ExCong.le .cp .c = true; simp [ExCong.le]
