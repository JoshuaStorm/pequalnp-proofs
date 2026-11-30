import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3414

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def readGate (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

theorem foldl_snoc_keeps {α β : Type _} (F : List α → β → α) (gs : List β) (init : List α) :
    init <+: gs.foldl (fun R g => R ++ [F R g]) init := by
  induction gs generalizing init with
  | nil => exact List.prefix_refl _
  | cons g gs ih => exact (List.prefix_append init [F init g]).trans (ih _)

theorem foldl_snoc_length {α β : Type _} (F : List α → β → α) (gs : List β) (init : List α) :
    (gs.foldl (fun R g => R ++ [F R g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih => simp [ih]; omega

theorem getD_of_initial {α : Type _} {P L : List α} (h : P <+: L) {i : ℕ} (hi : i < P.length)
    (d : α) : L.getD i d = P.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem foldl_snoc_split {α β : Type _} (F : List α → β → α) (gs : List β) (init : List α)
    (j : ℕ) (hj : j < gs.length) (d : α) :
    (gs.foldl (fun R g => R ++ [F R g]) init).getD (init.length + j) d
      = F ((gs.take j).foldl (fun R g => R ++ [F R g]) init) gs[j] ∧
    ((gs.take j).foldl (fun R g => R ++ [F R g]) init) <+:
      gs.foldl (fun R g => R ++ [F R g]) init ∧
    ((gs.take j).foldl (fun R g => R ++ [F R g]) init).length = init.length + j := by
  have hsplit : gs = gs.take j ++ gs[j] :: gs.drop (j + 1) := by simp
  set P := (gs.take j).foldl (fun R g => R ++ [F R g]) init with hP
  have hPl : P.length = init.length + j := by
    rw [hP, foldl_snoc_length F]; simp; omega
  have hpre : (P ++ [F P gs[j]]) <+: gs.foldl (fun R g => R ++ [F R g]) init := by
    conv_rhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
    exact foldl_snoc_keeps F _ _
  refine ⟨?_, (List.prefix_append P _).trans hpre, hPl⟩
  rw [getD_of_initial hpre (by simp; omega), ← hPl]
  simp

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length :=
  foldl_snoc_length readGate C.gates x

theorem wires_low (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  getD_of_initial (foldl_snoc_keeps readGate C.gates x) hi false

theorem wires_past (C : Circuit) (x : List Bool) (i : ℕ) (hi : x.length + C.gates.length ≤ i) :
    (C.wires x).getD i false = false := by
  apply List.getD_eq_default
  rw [wires_length]; exact hi

def refVal (ws : List Bool) : Bool ⊕ ℕ → Bool
  | .inl b => b
  | .inr w => ws.getD w false

def refValid (N : ℕ) : Bool ⊕ ℕ → Prop
  | .inl _ => True
  | .inr w => w < N

def smart (N : ℕ) (op : GateOp) (rs : List (Bool ⊕ ℕ)) : List Gate × (Bool ⊕ ℕ) :=
  match op, rs with
  | .and, [] => ([], .inl true)
  | .or, [] => ([], .inl false)
  | .not, [.inl b] => ([], .inl (!b))
  | .not, [.inr w] => ([⟨.not, [w]⟩], .inr N)
  | .and, [r] => ([], r)
  | .or, [r] => ([], r)
  | .and, [.inl false, _] => ([], .inl false)
  | .and, [_, .inl false] => ([], .inl false)
  | .and, [.inl true, r] => ([], r)
  | .and, [r, .inl true] => ([], r)
  | .or, [.inl true, _] => ([], .inl true)
  | .or, [_, .inl true] => ([], .inl true)
  | .or, [.inl false, r] => ([], r)
  | .or, [r, .inl false] => ([], r)
  | .and, [.inr a, .inr b] => ([⟨.and, [a,b]⟩], .inr N)
  | .or, [.inr a, .inr b] => ([⟨.or, [a,b]⟩], .inr N)
  | _, _ => ([], .inl false)

lemma smart_correct (N : ℕ) (op : GateOp) (rs : List (Bool ⊕ ℕ))
    (hop : op = .and ∨ op = .or ∨ op = .not)
    (hlen : rs.length ≤ 2) (hnot : op = .not → rs.length = 1)
    (hv : ∀ r ∈ rs, refValid N r) :
    let z := smart N op rs
    z.1.length ≤ 1 ∧ FanInTwo ⟨z.1, 0⟩ ∧ refValid (N + z.1.length) z.2 ∧
    ∀ ws : List Bool, ws.length = N →
      refVal ((Circuit.mk z.1 0).wires ws) z.2 = op.eval (rs.map (refVal ws)) := by
  rcases rs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;>
      simp_all [smart, refValid, refVal, GateOp.eval, FanInTwo]
  · rcases hop with rfl | rfl | rfl <;> cases a with
    | inl a => cases a <;> simp_all [smart, refValid, refVal, GateOp.eval, FanInTwo]
    | inr a =>
      simp_all [smart, refValid, refVal, Circuit.wires, GateOp.eval, FanInTwo]
  · rcases hop with rfl | rfl | rfl
    all_goals cases a with
    | inl a => cases a <;> cases b with
      | inl b => cases b <;> simp_all [smart, refValid, refVal, GateOp.eval, FanInTwo]
      | inr b => simp_all [smart, refValid, refVal, Circuit.wires, GateOp.eval, FanInTwo]
    | inr a => cases b with
      | inl b => cases b <;> simp_all [smart, refValid, refVal, Circuit.wires, GateOp.eval, FanInTwo]
      | inr b =>
        simp_all [smart, refValid, refVal, Circuit.wires, GateOp.eval, FanInTwo]
  · simp at hlen

lemma refValid_mono {N M : ℕ} (h : N ≤ M) {r : Bool ⊕ ℕ}
    (hr : refValid N r) : refValid M r := by
  cases r with
  | inl b => trivial
  | inr w => exact Nat.lt_of_lt_of_le hr h

lemma refVal_prefix {a z : List Bool} (h : a <+: z) {r : Bool ⊕ ℕ}
    (hr : refValid a.length r) : refVal z r = refVal a r := by
  cases r with
  | inl b => rfl
  | inr w => exact getD_of_initial h hr false

lemma wires_append (gs tail : List Gate) (ws : List Bool) :
    (Circuit.mk (gs ++ tail) 0).wires ws =
      (Circuit.mk tail 0).wires ((Circuit.mk gs 0).wires ws) := by
  simp [Circuit.wires, List.foldl_append]

lemma rep_extend {n : ℕ} {X : Type} (D : Circuit) (tail : List Gate)
    (f : X → Bool) (xs : X → List Bool) (hlen : ∀ x, (xs x).length = n)
    (hr : ∃ r, refValid (n + D.size) r ∧ ∀ x, refVal (D.wires (xs x)) r = f x) :
    ∃ r, refValid (n + D.size + tail.length) r ∧
      ∀ x, refVal ((Circuit.mk (D.gates ++ tail) 0).wires (xs x)) r = f x := by
  obtain ⟨r, hv, he⟩ := hr
  refine ⟨r, refValid_mono (by omega) hv, fun x => ?_⟩
  rw [wires_append]
  exact (refVal_prefix (foldl_snoc_keeps readGate tail (D.wires (xs x)))
    (by simpa [wires_length, hlen, Circuit.size] using hv)).trans (he x)

lemma assemble {n : ℕ} {X : Type} (D : Circuit) (g : Gate)
    (xs : X → List Bool) (hlen : ∀ x, (xs x).length = n)
    (f : ℕ → X → Bool)
    (hfan : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hglen : g.inputs.length ≤ 2) (hnot : g.op = .not → g.inputs.length = 1)
    (hreps : ∀ w, ∃ r, refValid (n + D.size) r ∧
      ∀ x, refVal (D.wires (xs x)) r = f w x) :
    ∃ tail : List Gate, tail.length ≤ 1 ∧ FanInTwo ⟨tail, 0⟩ ∧
      ∃ r, refValid (n + D.size + tail.length) r ∧
        ∀ x, refVal ((Circuit.mk (D.gates ++ tail) 0).wires (xs x)) r =
          g.op.eval (g.inputs.map (fun w => f w x)) := by
  classical
  choose rho hv he using hreps
  let z := smart (n + D.size) g.op (g.inputs.map rho)
  have hz := smart_correct (n + D.size) g.op (g.inputs.map rho) hfan
    (by simpa using hglen) (by simpa using hnot)
    (by simpa using fun w (_ : w ∈ g.inputs) => hv w)
  refine ⟨z.1, hz.1, hz.2.1, z.2, hz.2.2.1, fun x => ?_⟩
  rw [wires_append]
  change refVal ((Circuit.mk z.1 0).wires (D.wires (xs x))) z.2 = _
  rw [hz.2.2.2 (D.wires (xs x)) (by simp [wires_length, hlen, Circuit.size])]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro w hw
  exact he w x

lemma filter_succ {m : ℕ} (S : Finset (Fin m)) (t : ℕ) (ht : t < m) :
    (S.filter (fun j => j.val < t + 1)).card =
      (S.filter (fun j => j.val < t)).card + if (⟨t, ht⟩ : Fin m) ∈ S then 1 else 0 := by
  classical
  have he : S.filter (fun j => j.val < t + 1) =
      if (⟨t, ht⟩ : Fin m) ∈ S then
        insert ⟨t, ht⟩ (S.filter (fun j => j.val < t)) else S.filter (fun j => j.val < t) := by
    ext j
    by_cases hj : j.val = t
    · have heq : j = ⟨t, ht⟩ := Fin.ext hj
      subst j
      split_ifs <;> simp_all
    · have hne : j ≠ (⟨t, ht⟩ : Fin m) := fun h => hj (congrArg Fin.val h)
      split_ifs <;> simp_all <;> omega
  rw [he]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma synthesize {n m : ℕ} {X : Type} (xs : X → List Bool)
    (hlen : ∀ x, (xs x).length = n) (f : ℕ → X → Bool)
    (K P : Finset (Fin m)) (hdis : Disjoint K P)
    (hinput : ∀ w < n, ∃ r, refValid n r ∧ ∀ x, refVal (xs x) r = f w x)
    (hsteps : ∀ j : Fin m, j ∉ P →
      (∃ c, ∀ x, f (n + j.val) x = c) ∨
      (∃ w, w < n + j.val ∧ (∀ p ∈ P, w ≠ n + p.val) ∧
        ∀ x, f (n + j.val) x = f w x) ∨
      (j ∉ K ∧ ∃ g : Gate,
        (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 ∧
        (g.op = .not → g.inputs.length = 1) ∧
        (∀ w ∈ g.inputs, w < n + j.val → ∀ p ∈ P, w ≠ n + p.val) ∧
        ∀ x, f (n + j.val) x = g.op.eval (g.inputs.map
          (fun w => if w < n + j.val then f w x else false)))) :
    ∀ t ≤ m, ∃ D : Circuit, FanInTwo D ∧
      D.size + (K.filter (fun j => j.val < t)).card +
        (P.filter (fun j => j.val < t)).card ≤ t ∧
      ∀ w < n + t, (∀ p ∈ P, w ≠ n + p.val) →
        ∃ r, refValid (n + D.size) r ∧ ∀ x, refVal (D.wires (xs x)) r = f w x := by
  classical
  intro t ht
  induction t with
  | zero =>
    refine ⟨⟨[], 0⟩, by simp [FanInTwo], by simp [Circuit.size], ?_⟩
    intro w hw hwp
    simpa [Circuit.size, Circuit.wires] using hinput w (by omega)
  | succ t ih =>
    obtain ⟨D, hd, hc, hr⟩ := ih (by omega)
    have htm : t < m := by omega
    let j : Fin m := ⟨t, htm⟩
    have hK := filter_succ K t htm
    have hP := filter_succ P t htm
    by_cases hjp : j ∈ P
    · refine ⟨D, hd, ?_, ?_⟩
      · have hjk : j ∉ K := fun hk => Finset.disjoint_left.mp hdis hk hjp
        rw [hK, hP]
        simp only [show (⟨t, htm⟩ : Fin m) = j from rfl, hjp, hjk, ↓reduceIte]
        omega
      · intro w hw hwp
        apply hr w (by
          have : w ≠ n + t := hwp j hjp
          omega) hwp
    · have hjstep := hsteps j hjp
      rcases hjstep with ⟨c, he⟩ | ⟨w, hw, hwp, he⟩ | ⟨hjk, g, hg, hgl, hgn, hgp, he⟩
      · refine ⟨D, hd, ?_, ?_⟩
        · rw [hK, hP]
          simp only [show (⟨t, htm⟩ : Fin m) = j from rfl, hjp, ↓reduceIte]
          split_ifs <;> omega
        · intro w hw hwp
          by_cases hwt : w < n + t
          · exact hr w hwt hwp
          · have hwe : w = n + j.val := by dsimp [j]; omega
            subst w
            exact ⟨.inl c, trivial, fun x => (he x).symm⟩
      · obtain ⟨r, hv, hre⟩ := hr w hw hwp
        refine ⟨D, hd, ?_, ?_⟩
        · rw [hK, hP]
          simp only [show (⟨t, htm⟩ : Fin m) = j from rfl, hjp, ↓reduceIte]
          split_ifs <;> omega
        · intro u hu hup
          by_cases hut : u < n + t
          · exact hr u hut hup
          · have hue : u = n + j.val := by dsimp [j]; omega
            subst u
            exact ⟨r, hv, fun x => (hre x).trans (he x).symm⟩
      · let f' : ℕ → X → Bool := fun w x => if w < n + t ∧ (∀ p ∈ P, w ≠ n + p.val) then f w x else false
        have hrepr : ∀ w, ∃ r, refValid (n + D.size) r ∧
            ∀ x, refVal (D.wires (xs x)) r = f' w x := by
          intro w
          by_cases hw : w < n + t ∧ ∀ p ∈ P, w ≠ n + p.val
          · simpa only [f', ite_eq_left hw] using hr w hw.1 hw.2
          · exact ⟨.inl false, trivial, by simp [refVal, f', hw]⟩
        obtain ⟨tail, htl, htf, r, hv, hre⟩ := assemble D g xs hlen f' hg hgl hgn hrepr
        refine ⟨⟨D.gates ++ tail, 0⟩, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hd a ha
          · exact htf a ha
        · simp only [Circuit.size, List.length_append] at *
          rw [hK, hP]
          simp only [show (⟨t, htm⟩ : Fin m) = j from rfl, hjp, hjk, ↓reduceIte]
          omega
        · intro u hu hup
          by_cases hut : u < n + t
          · simpa [Circuit.size, List.length_append, Nat.add_assoc] using
              rep_extend D tail (f u) xs hlen (hr u hut hup)
          · have hue : u = n + j.val := by dsimp [j]; omega
            subst u
            refine ⟨r, by simpa [Circuit.size, Nat.add_assoc] using hv, fun x => ?_⟩
            rw [hre x, he x]
            congr 1
            apply List.map_congr_left
            intro w hw
            by_cases hwt : w < n + t
            · simp only [f', ite_eq_left (And.intro hwt (hgp w hw hwt)), show j.val = t from rfl, ite_eq_left hwt]
            · simp [f', hwt, show j.val = t from rfl]

lemma wires_gate_masked (n : ℕ) (C : Circuit) (x : List Bool) (hx : x.length = n)
    (j : Fin C.gates.length) :
    (C.wires x).getD (n + j.val) false =
      (C.gates.get j).op.eval ((C.gates.get j).inputs.map
        (fun w => if w < n + j.val then (C.wires x).getD w false else false)) := by
  obtain ⟨value, pre, len⟩ := foldl_snoc_split readGate C.gates x j.val j.isLt false
  rw [← hx]
  have hval : (C.wires x).getD (x.length + j.val) false =
      readGate ((C.gates.take j.val).foldl (fun R g => R ++ [readGate R g]) x)
        (C.gates.get j) := value
  rw [hval]
  unfold readGate
  congr 1
  apply List.map_congr_left
  intro w hw
  by_cases hwt : w < x.length + j.val
  · simp only [hwt, ↓reduceIte]
    exact (getD_of_initial pre (by omega) false).symm
  · simp only [hwt, ↓reduceIte]
    apply List.getD_eq_default
    change (List.foldl (fun R g => R ++ [readGate R g]) x (C.gates.take j.val)).length ≤ w
    omega

lemma gate_constant_input {X : Type} (op : GateOp) (ins : List ℕ) (f : ℕ → X → Bool)
    (hop : op = .and ∨ op = .or ∨ op = .not) (hlen : ins.length ≤ 2)
    (hnot : op = .not → ins.length = 1)
    (hc : ∃ w ∈ ins, ∃ c, ∀ x, f w x = c) :
    (∃ c, ∀ x, op.eval (ins.map (fun w => f w x)) = c) ∨
      ∃ w ∈ ins, ∀ x, op.eval (ins.map (fun w => f w x)) = f w x := by
  obtain ⟨w, hw, c, hc⟩ := hc
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · simp at hw
  · simp only [List.mem_singleton] at hw
    subst w
    rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨a, by simp, by simp [GateOp.eval]⟩
    · exact Or.inr ⟨a, by simp, by simp [GateOp.eval]⟩
    · exact Or.inl ⟨!c, by simp [GateOp.eval, hc]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hop with rfl | rfl | rfl
    all_goals try { simp at hnot }
    all_goals rcases hw with rfl | rfl
    all_goals cases c
    all_goals first
      | (refine Or.inl ⟨false, ?_⟩; simp [GateOp.eval, hc]; done)
      | (refine Or.inl ⟨true, ?_⟩; simp [GateOp.eval, hc]; done)
      | (refine Or.inr ⟨a, ?_, ?_⟩ <;> simp [GateOp.eval, hc])
      | (refine Or.inr ⟨b, ?_, ?_⟩ <;> simp [GateOp.eval, hc])
  · simp at hlen

lemma free_of_constant_input {n : ℕ} (C : Circuit) (v : Fin n) (b : Bool)
    (j : Fin C.gates.length) (hf : FanInTwo C)
    (hn : ∀ g ∈ C.gates, g.op = .not → g.inputs.length = 1)
    (hc : ∃ w ∈ (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool,
      (C.wires (List.ofFn (Function.update x v b))).getD w false = c) :
    (∃ c : Bool, ∀ x : Fin n → Bool,
      (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨
    ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool,
      (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false =
      (C.wires (List.ofFn (Function.update x v b))).getD w false := by
  let f : ℕ → (Fin n → Bool) → Bool := fun w x =>
    (C.wires (List.ofFn (Function.update x v b))).getD w false
  change (∃ c, ∀ x, f (n + j.val) x = c) ∨
    ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x, f (n + j.val) x = f w x
  let fm : ℕ → (Fin n → Bool) → Bool := fun w x =>
    if w < n + j.val then f w x else false
  have hgate (x : Fin n → Bool) : f (n + j.val) x =
      (C.gates.get j).op.eval ((C.gates.get j).inputs.map (fun w => fm w x)) :=
    wires_gate_masked n C _ (by simp) j
  have hgc : ∃ w ∈ (C.gates.get j).inputs, ∃ c, ∀ x, fm w x = c := by
    obtain ⟨w, hw, c, hc⟩ := hc
    change ∀ x, f w x = c at hc
    by_cases hwt : w < n + j.val
    · exact ⟨w, hw, c, by simpa only [fm, ite_eq_left hwt] using hc⟩
    · exact ⟨w, hw, false, by simp [fm, hwt]⟩
  have hmem : C.gates.get j ∈ C.gates := List.get_mem ..
  have hop : (C.gates.get j).op = .and ∨ (C.gates.get j).op = .or ∨
      (C.gates.get j).op = .not := by simpa using (hf _ hmem).1
  rcases gate_constant_input _ _ fm hop (hf _ hmem).2 (hn _ hmem) hgc with
    ⟨c, he⟩ | ⟨w, hw, he⟩
  · exact Or.inl ⟨c, fun x => (hgate x).trans (he x)⟩
  · by_cases hwt : w < n + j.val
    · exact Or.inr ⟨w, hw, hwt, fun x => (hgate x).trans (by simpa only [fm, ite_eq_left hwt] using he x)⟩
    · exact Or.inl ⟨false, fun x => (hgate x).trans (by simpa only [fm, ite_eq_right hwt] using he x)⟩

end PEqualNP.Outside.L_lib_3414

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_lib_3414

theorem PEqualNP.Outside.L_lib_3414 : (∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool) (K P : Finset (Fin C.gates.length)), PEqualNP.MetaComplexity.FanInTwo C → (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1) → (∃ y : Fin n → Bool, C.eval (List.ofFn (Function.update y v b)) = false) → Disjoint K P → (∀ j ∈ K, (∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨ (∃ w ∈ (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD w false = c) ∨ ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false) → (∀ p ∈ P, n + p.val ≠ C.output ∧ ∀ k : Fin C.gates.length, n + p.val ∈ (C.gates.get k).inputs → k ∈ P ∨ (k ∈ K ∧ ((∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = c) ∨ ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧ (w < n ∨ ∀ q ∈ P, w ≠ n + q.val) ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false))) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b))) := by
  classical
  intro n C v b K P hf hn hy hd hk hp
  let f : ℕ → (Fin n → Bool) → Bool := fun w x =>
    (C.wires (List.ofFn (Function.update x v b))).getD w false
  have hfree (j : Fin C.gates.length) (hjK : j ∈ K) (hjP : j ∉ P) :
      (∃ c, ∀ x, f (n + j.val) x = c) ∨
      ∃ w, w < n + j.val ∧ (∀ p ∈ P, w ≠ n + p.val) ∧
        ∀ x, f (n + j.val) x = f w x := by
    by_cases hread : ∃ p ∈ P, n + p.val ∈ (C.gates.get j).inputs
    · obtain ⟨p, hpP, hpj⟩ := hread
      rcases (hp p hpP).2 j hpj with h | ⟨_, he⟩
      · exact (hjP h).elim
      · rcases he with hc | ⟨w, hw, hlt, hne, hwP, he⟩
        · exact Or.inl hc
        · refine Or.inr ⟨w, hlt, ?_, he⟩
          intro q hq
          rcases hwP with hwi | hwP
          · omega
          · exact hwP q hq
    · have hraw : (∃ c, ∀ x, f (n + j.val) x = c) ∨
          ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧
            ∀ x, f (n + j.val) x = f w x := by
        rcases hk j hjK with hc | hi | hw
        · exact Or.inl hc
        · exact free_of_constant_input C v b j hf hn hi
        · exact Or.inr hw
      rcases hraw with hc | ⟨w, hw, hlt, he⟩
      · exact Or.inl hc
      · refine Or.inr ⟨w, hlt, ?_, he⟩
        intro p hpP heq
        exact hread ⟨p, hpP, heq ▸ hw⟩
  have hinput : ∀ w < n, ∃ r, refValid n r ∧
      ∀ x : Fin n → Bool, refVal (List.ofFn x) r = f w x := by
    intro w hw
    have hval (x : Fin n → Bool) : f w x = Function.update x v b ⟨w, hw⟩ := by
      dsimp [f]
      rw [wires_low C _ w (by simpa)]
      simp [List.getD_eq_getElem?_getD, hw]
    by_cases heq : (⟨w, hw⟩ : Fin n) = v
    · refine ⟨.inl b, trivial, fun x => ?_⟩
      rw [hval, heq]
      simp [refVal]
    · refine ⟨.inr w, hw, fun x => ?_⟩
      rw [hval]
      simp [refVal, List.getD_eq_getElem?_getD, hw, Function.update_of_ne heq]
  have hsteps : ∀ j : Fin C.gates.length, j ∉ P →
      (∃ c, ∀ x, f (n + j.val) x = c) ∨
      (∃ w, w < n + j.val ∧ (∀ p ∈ P, w ≠ n + p.val) ∧
        ∀ x, f (n + j.val) x = f w x) ∨
      (j ∉ K ∧ ∃ g : Gate,
        (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 ∧
        (g.op = .not → g.inputs.length = 1) ∧
        (∀ w ∈ g.inputs, w < n + j.val → ∀ p ∈ P, w ≠ n + p.val) ∧
        ∀ x, f (n + j.val) x = g.op.eval (g.inputs.map
          (fun w => if w < n + j.val then f w x else false))) := by
    intro j hjP
    by_cases hjK : j ∈ K
    · rcases hfree j hjK hjP with hc | hw
      · exact Or.inl hc
      · exact Or.inr (Or.inl hw)
    · refine Or.inr (Or.inr ⟨hjK, C.gates.get j, ?_, ?_, ?_, ?_, ?_⟩)
      · simpa using (hf _ (List.get_mem ..)).1
      · exact (hf _ (List.get_mem ..)).2
      · exact hn _ (List.get_mem ..)
      · intro w hw hwt p hpP heq
        have hr := (hp p hpP).2 j (heq ▸ hw)
        rcases hr with h | ⟨h, _⟩
        · exact hjP h
        · exact hjK h
      · intro x
        exact wires_gate_masked n C _ (by simp) j
  obtain ⟨D, hD, hsize, hreps⟩ := synthesize (fun x : Fin n → Bool => List.ofFn x)
    (by intro x; simp) f K P hd hinput hsteps C.gates.length (by rfl)
  have hsize' : D.size + K.card + P.card ≤ C.size := by
    simpa [Circuit.size] using hsize
  have houtput : ∀ p ∈ P, C.output ≠ n + p.val := by
    intro p hpP
    exact (hp p hpP).1.symm
  by_cases hout : C.output < n + C.gates.length
  · obtain ⟨r, hv, he⟩ := hreps C.output hout houtput
    cases r with
    | inl c =>
      have hc : c = false := by
        obtain ⟨y, hy⟩ := hy
        exact (he y).trans hy
      refine ⟨⟨[], n⟩, by simp [FanInTwo], ?_, ?_⟩
      · simp only [Circuit.size, List.length_nil] at *
        omega
      · intro x
        change (List.ofFn x).getD n false = f C.output x
        rw [← he x, hc]
        simp [refVal]
    | inr w =>
      exact ⟨⟨D.gates, w⟩, hD, hsize', he⟩
  · refine ⟨⟨[], n⟩, by simp [FanInTwo], ?_, ?_⟩
    · simp only [Circuit.size, List.length_nil] at *
      omega
    · intro x
      change (List.ofFn x).getD n false = (C.wires _).getD C.output false
      rw [wires_past C _ C.output (by simpa using Nat.le_of_not_gt hout)]
      simp
