/-
  lib/acc/AccFmCirc.lean — T46 shared library, P vs NP cell 5' (round 1527, S5-b step 3). Twenty-five ACC0 formulas
  (one for each pair (c, d) of the width-5 reachability outputs) become one block circuit in the form CompG asks for.
  Their node tables are built one after another (tbF), the layered circuit of LibAccFmLay reads the inputs below
  nin = 25 n (cut: an input at or above nin reads as false, which does not change rch), and an output layer copies the
  25 root literals to gates 5 c + d. Every gate is an AccG Q gate when every mod gate of the formulas has modulus 0 or a
  divisor of Q (modP), the circuit has dd + 2 layers when the formulas have depth at most dd, and its wires are at most
  (dd + 1) (2 tabW) + 25 with tabW the number of node inputs of the table.
    cut, lay1c, circc                  the circuit computes the node values of the cut input
    tbF, tbF_ok                        the table of several formulas, every root literal keeps its value
    modP, TM, tab_mod, tbF_mod         moduli of the formulas reach the table
    md_zero_eq, md_dvd_md, gate_accG   gates of the table depend only on (md Q s, s = 0)
    nodeW, tabW, cnt_nz, lay_wl        wire bounds
    rch_congr                          rch reads only the inputs below 25 n
    circL, comp_of_forms               the CompG statement
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccFmLay
namespace LibAccFmCirc
set_option autoImplicit false
open LibMod (md dv)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccFmTab (Node Tab lit allR anyR cntR nzB nodeV val ext tbA tbL WF Ext allL allL_mono val_ext tab_ok
  ext_trans ext_ext lit_congr beq_lt)
open LibAccFmLay (bI isZ gi gval wNode pNode wFn pF sgn wF hF wL hL rep circ rep_ok layG_below gsum_pt gval_gi nzB_bI
  dv2_lt gi_lt nodeV_x cntL gsum_add)
open LibAccW5SplitG (layG upG upG_app gok CompG AccG)
open LibAccW5Split (len wC wC_app len_app okC_app strip_app)
open LibAccW5Par (strip lastK okC wl nz)
open LibAccW5Reach (rch orN ed orN_congr lt25)
open LibAccDepGen (Lay)
open Found.Pnp815 (AF AFL evA dpA)

def cut (x : Nat → Bool) (R : Nat) : Nat → Bool := fun t => x t && Nat.blt t R

theorem allL_true (x : Nat → Bool) (T : Tab) : ∀ cs : List (Nat × Bool), allL (fun c => (fun _ : Nat => false) c.1 = val x T 0 c.1) cs
  | [] => True.intro
  | _ :: l => ⟨rfl, allL_true x T l⟩

/-- **lay1c.** The first layer computes round 1 of every node for the cut input. -/
theorem lay1c (x : Nat → Bool) (T : Tab) (nin : Nat) :
    ∀ i, i < 2 * T.1 → layG nin (wF T) (hF T) (fun t => bI (x t)) i = gval (cut x nin) T 1 i := by
  intro i _
  show sgn i (pF (T.2 (dv 2 i)) (gsum (fun t => wFn (T.2 (dv 2 i)) t * bI (x t)) nin))
    = sgn i (nodeV (cut x nin) (val (cut x nin) T 0) (T.2 (dv 2 i)))
  match T.2 (dv 2 i) with
  | (0, a, cs) =>
    show sgn i (nzB (gsum (fun t => cond (Nat.beq t a) 1 0 * bI (x t)) nin)) = sgn i (x a && Nat.blt a nin)
    cases hb : Nat.blt a nin with
    | true =>
      rw [gsum_pt (fun t => bI (x t)) a nin (Nat.le_of_ble_eq_true hb), nzB_bI]
      cases x a <;> rfl
    | false =>
      have z := LibAccFmLay.gsum_pt.zero_below (fun t => bI (x t)) a nin (fun t ht => by
        cases e : Nat.beq t a with
        | false => rfl
        | true =>
          have ta : t = a := LibMod.beq_true e
          rw [ta] at ht
          have hb2 : Nat.blt a nin = true := Nat.ble_eq_true_of_le ht
          rw [hb] at hb2; exact nomatch hb2)
      rw [z]
      cases x a <;> rfl
  | (k + 1, a, cs) =>
    show sgn i (nodeV (fun _ => false) (fun _ => false) (k + 1, a, cs)) = sgn i (nodeV (cut x nin) (val (cut x nin) T 0) (k + 1, a, cs))
    rw [nodeV_x (fun _ => false) (cut x nin) (fun _ => false) k a cs]
    exact congrArg (sgn i) (LibAccFmTab.nodeV_congr (cut x nin) _ _ _ (allL_true (cut x nin) T cs))

/-- **circc.** 1 + t layers compute round 1 + t of every node for the cut input. -/
theorem circc (x : Nat → Bool) (T : Tab) (nin : Nat) (hw : WF T) (t : Nat) :
    ∀ i, i < 2 * T.1 → upG (circ T nin t) (fun u => bI (x u)) i = gval (cut x nin) T (1 + t) i := fun i hi =>
  rep_ok (cut x nin) T hw t 1 _ (Nat.le_refl 1) (lay1c x T nin) i hi

/-! ## Tables of several formulas -/

def tbF (F : Nat → AF) : Nat → Tab → Tab × (Nat → Nat × Bool)
  | 0, T => (T, fun _ => (0, false))
  | k + 1, T => ((tbA (F k) (tbF F k T).1).1,
      fun i => cond (Nat.beq i k) (tbA (F k) (tbF F k T).1).2 ((tbF F k T).2 i))

theorem lt_of_ne_succ {i k : Nat} (h : i < k + 1) (e : Nat.beq i k = false) : i < k := by
  cases Nat.lt_or_ge i k with
  | inl l => exact l
  | inr g =>
    have : i = k := Nat.le_antisymm (Nat.le_of_lt_succ h) g
    rw [this, LibMod.beq_self] at e; exact nomatch e

/-- **tbF_ok.** The table of F 0, ..., F (k - 1) is well formed, extends T, and the root literal of F i carries
    evA x (F i) from round dpA (F i) + 1 on. -/
theorem tbF_ok (F : Nat → AF) : ∀ (k : Nat) (T : Tab), WF T → WF (tbF F k T).1 ∧ Ext T (tbF F k T).1 ∧
    (∀ i, i < k → ((tbF F k T).2 i).1 < (tbF F k T).1.1) ∧
    ∀ i, i < k → ∀ (x : Nat → Bool) (t : Nat), dpA (F i) + 1 ≤ t → lit (val x (tbF F k T).1 t) ((tbF F k T).2 i) = evA x (F i)
  | 0, T, hw => ⟨hw, LibAccFmTab.ext_refl T, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, T, hw =>
    match tbF_ok F k T hw with
    | ⟨p1, p2, p3, p4⟩ =>
    match tab_ok (F k) (tbF F k T).1 p1 with
    | ⟨q1, q2, q3, q4⟩ => ⟨q1, ext_trans _ _ _ p2 q2, fun i hi => by
        show (cond (Nat.beq i k) (tbA (F k) (tbF F k T).1).2 ((tbF F k T).2 i)).1 < (tbA (F k) (tbF F k T).1).1.1
        cases e : Nat.beq i k with
        | true => exact q3
        | false => exact Nat.lt_of_lt_of_le (p3 i (lt_of_ne_succ hi e)) q2.1,
      fun i hi x t ht => by
        show lit (val x (tbA (F k) (tbF F k T).1).1 t) (cond (Nat.beq i k) (tbA (F k) (tbF F k T).1).2 ((tbF F k T).2 i)) = _
        cases e : Nat.beq i k with
        | true =>
          have ik : i = k := LibMod.beq_true e
          rw [ik] at ht ⊢
          exact q4 x t ht
        | false =>
          have hik := lt_of_ne_succ hi e
          show lit (val x (tbA (F k) (tbF F k T).1).1 t) ((tbF F k T).2 i) = _
          rw [← p4 i hik x t ht]
          exact lit_congr _ _ _ (val_ext x _ _ p1 q2 t _ (p3 i hik))⟩

/-! ## Moduli -/

def modN (P : Nat → Prop) : Node → Prop
  | (0, _, _) => True
  | (1, _, _) => True
  | (2, _, _) => True
  | (_ + 3, m, _) => P m

mutual
def modP (P : Nat → Prop) : AF → Prop
  | .var _ => True
  | .neg f => modP P f
  | .andG l => modPL P l
  | .orG l => modPL P l
  | .modG m l => P m ∧ modPL P l
def modPL (P : Nat → Prop) : AFL → Prop
  | .nil => True
  | .cons f l => modP P f ∧ modPL P l
end

def TM (P : Nat → Prop) (T : Tab) : Prop := ∀ j, j < T.1 → modN P (T.2 j)

theorem tm_ext (P : Nat → Prop) (T : Tab) (n : Node) (ht : TM P T) (hn : modN P n) : TM P (ext T n) := by
  intro j hj
  show modN P (cond (Nat.beq j T.1) n (T.2 j))
  cases e : Nat.beq j T.1 with
  | true => exact hn
  | false => exact ht j (lt_of_ne_succ hj e)

mutual
theorem tab_mod (P : Nat → Prop) : ∀ (f : AF) (T : Tab), modP P f → TM P T → TM P (tbA f T).1
  | .var i, T, _, ht => tm_ext P T (0, i, []) ht True.intro
  | .neg f, T, hf, ht => tab_mod P f T hf ht
  | .andG l, T, hf, ht => tm_ext P _ (1, 0, (tbL l T).2) (tabL_mod P l T hf ht) True.intro
  | .orG l, T, hf, ht => tm_ext P _ (2, 0, (tbL l T).2) (tabL_mod P l T hf ht) True.intro
  | .modG m l, T, hf, ht => tm_ext P _ (3, m, (tbL l T).2) (tabL_mod P l T hf.2 ht) hf.1
theorem tabL_mod (P : Nat → Prop) : ∀ (l : AFL) (T : Tab), modPL P l → TM P T → TM P (tbL l T).1
  | .nil, _, _, ht => ht
  | .cons f l, T, hf, ht => tabL_mod P l (tbA f T).1 hf.2 (tab_mod P f T hf.1 ht)
end

theorem tbF_mod (P : Nat → Prop) (F : Nat → AF) : ∀ (k : Nat) (T : Tab), (∀ i, i < k → modP P (F i)) → TM P T →
    TM P (tbF F k T).1
  | 0, _, _, ht => ht
  | k + 1, T, hf, ht => tab_mod P (F k) _ (hf k (Nat.lt_succ_self k))
      (tbF_mod P F k T (fun i hi => hf i (Nat.lt_succ_of_lt hi)) ht)

/-! ## Gate class -/

theorem md_zero_eq : ∀ a, md 0 a = a
  | 0 => rfl
  | a + 1 => by
    show cond (Nat.beq (md 0 a + 1) 0) 0 (md 0 a + 1) = a + 1
    rw [md_zero_eq a]; rfl

theorem md_dvd_md (m Q s : Nat) (hm : 0 < m) (hd : m ∣ Q) : md m (md Q s) = md m s :=
  match hd with
  | ⟨k, hk⟩ => by
    have e : s = md Q s + m * (k * dv Q s) := by
      have sp := LibMod.spec Q s
      generalize md Q s = r at sp ⊢
      generalize dv Q s = q at sp ⊢
      rw [hk] at sp
      rw [sp]
      show m * k * q + r = r + m * (k * q)
      lib_nat
    have h2 := LibMod.md_add_mul hm (md Q s) (k * dv Q s)
    rw [← e] at h2
    exact h2.symm

theorem nzB_eq (s : Nat) : nzB s = !(Nat.beq s 0) := by cases s <;> rfl

/-- **gate_accG.** A table gate (later layer) is an AccG Q gate. -/
theorem gate_accG (P : Nat → Prop) (Q : Nat) (hP : ∀ m, P m → m = 0 ∨ m ∣ Q) (i : Nat) :
    ∀ n : Node, modN P n → AccG Q (fun s => sgn i (pNode n s))
  | (0, _, _), _ => ⟨fun _ z => sgn i (!z), fun s => by show sgn i (nzB s) = _; rw [nzB_eq]⟩
  | (1, _, _), _ => ⟨fun _ z => sgn i z, fun _ => rfl⟩
  | (2, _, _), _ => ⟨fun _ z => sgn i (!z), fun s => by show sgn i (nzB s) = _; rw [nzB_eq]⟩
  | (k + 3, m, cs), h => by
    have z0 : AccG Q (fun s => sgn i (pNode (k + 3, 0, cs) s)) := ⟨fun _ z => sgn i (!z), fun s => by
        show sgn i (nzB (md 0 s)) = _; rw [md_zero_eq, nzB_eq]⟩
    cases hP m h with
    | inl h0 => rw [h0]; exact z0
    | inr hd =>
      cases m with
      | zero => exact z0
      | succ m' => exact ⟨fun r _ => sgn i (nzB (md (m' + 1) r)), fun s => by
          show sgn i (nzB (md (m' + 1) s)) = sgn i (nzB (md (m' + 1) (md Q s)))
          rw [md_dvd_md (m' + 1) Q s (Nat.zero_lt_succ m') hd]⟩

theorem gate1_accG (Q : Nat) (i : Nat) : ∀ n : Node, AccG Q (fun s => sgn i (pF n s))
  | (0, _, _) => ⟨fun _ z => sgn i (!z), fun s => by show sgn i (nzB s) = _; rw [nzB_eq]⟩
  | (k + 1, a, cs) => ⟨fun _ _ => sgn i (nodeV (fun _ => false) (fun _ => false) (k + 1, a, cs)), fun _ => rfl⟩

/-! ## Wires -/

def lenL : List (Nat × Bool) → Nat
  | [] => 0
  | _ :: l => lenL l + 1

def nodeW : Node → Nat
  | (0, _, _) => 1
  | (_ + 1, _, cs) => lenL cs

def tabW (T : Tab) : Nat := gsum (fun j => nodeW (T.2 j)) T.1

theorem gle (f g : Nat → Nat) : ∀ N, (∀ i, i < N → f i ≤ g i) → gsum f N ≤ gsum g N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => Nat.add_le_add (gle f g N (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h N (Nat.lt_succ_self N))

theorem nz_add (a b : Nat) : nz (a + b) ≤ nz a + nz b := by
  cases a with
  | zero => show nz (0 + b) ≤ 0 + nz b; rw [Nat.zero_add, Nat.zero_add]; exact Nat.le_refl _
  | succ a =>
    show nz (a + 1 + b) ≤ 1 + nz b
    rw [show a + 1 + b = (a + b) + 1 from Nat.succ_add a b]
    exact Nat.le_add_right 1 _

theorem pt_le (a R : Nat) : gsum (fun t => nz (cond (Nat.beq t a) 1 0)) R ≤ 1 := by
  have e : ∀ t, t < R → nz (cond (Nat.beq t a) 1 0) = cond (Nat.beq t a) 1 0 * (fun _ => 1) t := fun t _ => by
    cases Nat.beq t a <;> rfl
  rw [gsum_congr _ _ R e]
  cases Nat.lt_or_ge a R with
  | inl l => rw [gsum_pt (fun _ => 1) a R l]; exact Nat.le_refl 1
  | inr g =>
    rw [LibAccFmLay.gsum_pt.zero_below (fun _ => 1) a R (fun t ht => beq_lt (Nat.lt_of_lt_of_le ht g))]
    exact Nat.zero_le 1

/-- **cnt_nz.** A gate with child weights cntL has at most as many wires as children. -/
theorem cnt_nz (f : Nat × Bool → Nat) (R : Nat) : ∀ cs, gsum (fun t => nz (cntL f t cs)) R ≤ lenL cs
  | [] => by
    have z : ∀ R, gsum (fun t => nz (cntL f t [])) R = 0 := fun R => by
      induction R with
      | zero => rfl
      | succ R ih => show gsum (fun t => nz (cntL f t [])) R + 0 = 0; rw [ih]
    rw [z R]; exact Nat.le_refl 0
  | c :: l => by
    have h1 := gle (fun t => nz (cntL f t (c :: l))) (fun t => nz (cntL f t l) + nz (cond (Nat.beq t (f c)) 1 0)) R
      (fun t _ => nz_add _ _)
    rw [gsum_add] at h1
    exact Nat.le_trans h1 (Nat.add_le_add (cnt_nz f R l) (pt_le (f c) R))

theorem gsum_dv2 (g : Nat → Nat) : ∀ N, gsum (fun i => g (dv 2 i)) (2 * N) = 2 * gsum g N
  | 0 => rfl
  | N + 1 => by
    show gsum (fun i => g (dv 2 i)) (2 * N) + g (dv 2 (2 * N + 0)) + g (dv 2 (2 * N + 1)) = 2 * (gsum g N + g N)
    rw [gsum_dv2 g N, (LibMod.md_unique (Nat.zero_lt_succ 1) (show 2 * N + 0 = 2 * N + 0 from rfl)).2,
      (LibMod.md_unique (Nat.lt_succ_self 1) (show 2 * N + 1 = 2 * N + 1 from rfl)).2]
    generalize gsum g N = A; generalize g N = B
    lib_nat

theorem lay_wl (T : Tab) : wl (2 * T.1) (2 * T.1, wL T, hL T) ≤ 2 * tabW T := by
  show gsum (fun i => gsum (fun t => nz (wNode (T.2 (dv 2 i)) (dv 2 i) t)) (2 * T.1)) (2 * T.1) ≤ 2 * tabW T
  rw [show 2 * tabW T = gsum (fun i => nodeW (T.2 (dv 2 i))) (2 * T.1) from (gsum_dv2 (fun j => nodeW (T.2 j)) T.1).symm]
  refine gle _ _ _ (fun i _ => ?_)
  match T.2 (dv 2 i) with
  | (0, _, _) => exact pt_le _ _
  | (1, _, cs) => exact cnt_nz _ _ cs
  | (2, _, cs) => exact cnt_nz _ _ cs
  | (_ + 3, _, cs) => exact cnt_nz _ _ cs

theorem lay1_wl (T : Tab) (nin : Nat) : wl (2 * T.1) (nin, wF T, hF T) ≤ 2 * tabW T := by
  show gsum (fun i => gsum (fun t => nz (wFn (T.2 (dv 2 i)) t)) nin) (2 * T.1) ≤ 2 * tabW T
  rw [show 2 * tabW T = gsum (fun i => nodeW (T.2 (dv 2 i))) (2 * T.1) from (gsum_dv2 (fun j => nodeW (T.2 j)) T.1).symm]
  refine gle _ _ _ (fun i _ => ?_)
  match T.2 (dv 2 i) with
  | (0, a, _) => exact pt_le a nin
  | (_ + 1, _, cs) =>
    have z : ∀ R, gsum (fun t => nz (wFn (0 + 1, 0, cs) t)) R = 0 := fun R => by
      induction R with
      | zero => rfl
      | succ R ih => show gsum (fun t => nz (wFn (0 + 1, 0, cs) t)) R + 0 = 0; rw [ih]
    show gsum (fun t => nz 0) nin ≤ lenL cs
    have z2 := z nin
    exact Nat.le_trans (Nat.le_of_eq z2) (Nat.zero_le _)

/-! ## rch reads only the inputs below 25 n -/

theorem rch_congr (x y : Nat → Bool) : ∀ n a b, b < 5 → (∀ t, t < 25 * n → x t = y t) → rch x n a b = rch y n a b
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, hb, h => by
    show orN (fun c => rch x n a c && ed x n c b) 5 = orN (fun c => rch y n a c && ed y n c b) 5
    exact orN_congr _ _ 5 (fun c hc => by
      have hlt : 25 * n + (5 * c + b) < 25 * (n + 1) := Nat.add_lt_add_left (lt25 c b hc hb) (25 * n)
      have e1 := rch_congr x y n a c hc (fun t ht => h t (Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left 25 (Nat.le_succ n))))
      have e2 : ed x n c b = ed y n c b := by
        show x (25 * n + 5 * c + b) = y (25 * n + 5 * c + b)
        rw [Nat.add_assoc]; exact h _ hlt
      rw [e1, e2])

/-! ## The circuit -/

def repP (L : Lay) (K : Nat) : Nat → List (Lay × Nat)
  | 0 => []
  | t + 1 => (L, K) :: repP L K t

def outL (N : Nat) (r : Nat → Nat × Bool) : Lay := (2 * N, fun i t => cond (Nat.beq t (gi (r i))) 1 0, fun _ s => bI (nzB s))

def circL (T : Tab) (nin dd : Nat) (r : Nat → Nat × Bool) : List (Lay × Nat) :=
  ((nin, wF T, hF T), 2 * T.1) :: (repP (2 * T.1, wL T, hL T) (2 * T.1) dd ++ [(outL T.1 r, 25)])

theorem strip_repP (L : Lay) (K : Nat) : ∀ t, strip (repP L K t) = rep L t
  | 0 => rfl
  | t + 1 => by show L :: strip (repP L K t) = L :: rep L t; rw [strip_repP L K t]

theorem strip_circL (T : Tab) (nin dd : Nat) (r : Nat → Nat × Bool) :
    strip (circL T nin dd r) = circ T nin dd ++ [outL T.1 r] := by
  show (nin, wF T, hF T) :: strip (repP (2 * T.1, wL T, hL T) (2 * T.1) dd ++ [(outL T.1 r, 25)]) = _
  rw [strip_app, strip_repP]; rfl

theorem okC_tail (T : Tab) (r : Nat → Nat × Bool) (hN : 0 < 2 * T.1) : ∀ t,
    okC (2 * T.1) (repP (2 * T.1, wL T, hL T) (2 * T.1) t ++ [(outL T.1 r, 25)])
  | 0 => ⟨hN, Nat.le_refl _, Nat.zero_lt_succ 24⟩
  | t + 1 => ⟨hN, Nat.le_refl _, okC_tail T r hN t⟩

theorem lastK_tail (T : Tab) (r : Nat → Nat × Bool) : ∀ (t Kp : Nat),
    lastK Kp (repP (2 * T.1, wL T, hL T) (2 * T.1) t ++ [(outL T.1 r, 25)]) = 25
  | 0, _ => rfl
  | t + 1, _ => lastK_tail T r t _

theorem len_repP (L : Lay) (K : Nat) : ∀ t, len (repP L K t) = t
  | 0 => rfl
  | t + 1 => by show len (repP L K t) + 1 = t + 1; rw [len_repP L K t]

theorem wC_repP (L : Lay) (K : Nat) : ∀ t, wC (repP L K t) = t * wl K L
  | 0 => (Nat.zero_mul _).symm
  | t + 1 => by
    show wl K L + wC (repP L K t) = (t + 1) * wl K L
    rw [wC_repP L K t]
    generalize wl K L = A
    lib_nat

theorem out_wl (N : Nat) (r : Nat → Nat × Bool) : wl 25 (outL N r) ≤ 25 := by
  show gsum (fun i => gsum (fun t => nz (cond (Nat.beq t (gi (r i))) 1 0)) (2 * N)) 25 ≤ gsum (fun _ => 1) 25
  exact gle _ _ 25 (fun i _ => pt_le _ _)

theorem gok_tail (Q : Nat) (P : Nat → Prop) (hP : ∀ m, P m → m = 0 ∨ m ∣ Q) (T : Tab) (r : Nat → Nat × Bool)
    (ht : TM P T) : ∀ t, gok (AccG Q) (repP (2 * T.1, wL T, hL T) (2 * T.1) t ++ [(outL T.1 r, 25)])
  | 0 => ⟨fun _ _ => ⟨fun _ z => bI (!z), fun s => by show bI (nzB s) = _; rw [nzB_eq]⟩, True.intro⟩
  | t + 1 => ⟨fun i hi => gate_accG P Q hP i (T.2 (dv 2 i)) (ht _ (dv2_lt i T.1 hi)), gok_tail Q P hP T r ht t⟩

def T0 : Tab := (0, fun _ => (0, 0, []))

theorem wf_T0 : WF T0 := fun _ h => absurd h (Nat.not_lt_zero _)
theorem tm_T0 (P : Nat → Prop) : TM P T0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem cut_eq (x : Nat → Bool) (R t : Nat) (h : t < R) : cut x R t = x t := by
  show (x t && Nat.ble (t + 1) R) = x t
  rw [Nat.ble_eq_true_of_le h]; cases x t <;> rfl

/-- **comp_of_forms.** Twenty-five formulas F (5 c + d) of depth at most dd, with moduli 0 or divisors of Q, that
    compute rch x n c d give a CompG (AccG Q) circuit with dd + 2 layers and at most (dd + 1) (2 tabW) + 25 wires,
    tabW of the table of the formulas. -/
theorem comp_of_forms (P : Nat → Prop) (Q n dd : Nat) (F : Nat → AF) (hP : ∀ m, P m → m = 0 ∨ m ∣ Q) (hn : 0 < n)
    (hd : ∀ k, k < 25 → dpA (F k) ≤ dd) (hm : ∀ k, k < 25 → modP P (F k))
    (hv : ∀ c d, c < 5 → d < 5 → ∀ x, evA x (F (5 * c + d)) = rch x n c d) :
    CompG (AccG Q) n (dd + 2) ((dd + 1) * (2 * tabW (tbF F 25 T0).1) + 25) := by
  have ok := tbF_ok F 25 T0 wf_T0
  have tm := tbF_mod P F 25 T0 hm (tm_T0 P)
  generalize hT : (tbF F 25 T0).1 = T at ok tm
  generalize hr : (tbF F 25 T0).2 = r at ok
  match ok with
  | ⟨hw, _, hb, hval⟩ =>
  have hN : 0 < 2 * T.1 := Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.lt_of_le_of_lt (Nat.zero_le _) (hb 0 (Nat.zero_lt_succ 24)))
  refine ⟨circL T (25 * n) dd r, ⟨Nat.mul_pos (Nat.zero_lt_succ 24) hn, Nat.le_refl _, okC_tail T r hN dd⟩,
    lastK_tail T r dd _, ?_, ?_, ⟨fun i hi => gate1_accG Q i (T.2 (dv 2 i)), gok_tail Q P hP T r tm dd⟩, ?_⟩
  · show len (repP (2 * T.1, wL T, hL T) (2 * T.1) dd ++ [(outL T.1 r, 25)]) + 1 ≤ dd + 2
    rw [len_app, len_repP]; exact Nat.le_refl _
  · show wl (2 * T.1) (25 * n, wF T, hF T) + wC (repP (2 * T.1, wL T, hL T) (2 * T.1) dd ++ [(outL T.1 r, 25)]) ≤ _
    rw [wC_app, wC_repP]
    show wl (2 * T.1) (25 * n, wF T, hF T) + (dd * wl (2 * T.1) (2 * T.1, wL T, hL T) + (wl 25 (outL T.1 r) + 0)) ≤ _
    have a1 := lay1_wl T (25 * n)
    have a2 := Nat.mul_le_mul_left dd (lay_wl T)
    have a3 := out_wl T.1 r
    have s := Nat.add_le_add a1 (Nat.add_le_add a2 (Nat.add_le_add a3 (Nat.le_refl 0)))
    refine Nat.le_trans s (Nat.le_of_eq ?_)
    generalize 2 * tabW T = B
    lib_nat
  · intro x c d hc hd5
    rw [strip_circL, upG_app]
    show bI (nzB (gsum (fun t => cond (Nat.beq t (gi (r (5 * c + d)))) 1 0 * upG (circ T (25 * n) dd) (fun u => bI (x u)) t) (2 * T.1))) = _
    have hk := lt25 c d hc hd5
    have hgi : gi (r (5 * c + d)) < 2 * T.1 := gi_lt _ T.1 (hb _ hk)
    rw [gsum_congr _ (fun t => cond (Nat.beq t (gi (r (5 * c + d)))) 1 0 * gval (cut x (25 * n)) T (1 + dd) t) _
      (fun t ht => by rw [circc x T (25 * n) hw dd t ht]),
      gsum_pt _ _ _ hgi, gval_gi, nzB_bI,
      hval _ hk (cut x (25 * n)) (1 + dd) (by rw [Nat.add_comm 1 dd]; exact Nat.succ_le_succ (hd _ hk)),
      hv c d hc hd5]
    exact congrArg bI (rch_congr _ _ n c d hd5 (fun t ht => cut_eq x _ t ht))

end LibAccFmCirc

#print axioms LibAccFmCirc.allL_true
#print axioms LibAccFmCirc.lay1c
#print axioms LibAccFmCirc.circc
#print axioms LibAccFmCirc.lt_of_ne_succ
#print axioms LibAccFmCirc.tbF_ok
#print axioms LibAccFmCirc.tm_ext
#print axioms LibAccFmCirc.tab_mod
#print axioms LibAccFmCirc.tabL_mod
#print axioms LibAccFmCirc.tbF_mod
#print axioms LibAccFmCirc.md_zero_eq
#print axioms LibAccFmCirc.md_dvd_md
#print axioms LibAccFmCirc.nzB_eq
#print axioms LibAccFmCirc.gate_accG
#print axioms LibAccFmCirc.gate1_accG
#print axioms LibAccFmCirc.gle
#print axioms LibAccFmCirc.nz_add
#print axioms LibAccFmCirc.pt_le
#print axioms LibAccFmCirc.cnt_nz
#print axioms LibAccFmCirc.gsum_dv2
#print axioms LibAccFmCirc.lay_wl
#print axioms LibAccFmCirc.lay1_wl
#print axioms LibAccFmCirc.rch_congr
#print axioms LibAccFmCirc.strip_repP
#print axioms LibAccFmCirc.strip_circL
#print axioms LibAccFmCirc.okC_tail
#print axioms LibAccFmCirc.lastK_tail
#print axioms LibAccFmCirc.len_repP
#print axioms LibAccFmCirc.wC_repP
#print axioms LibAccFmCirc.out_wl
#print axioms LibAccFmCirc.gok_tail
#print axioms LibAccFmCirc.wf_T0
#print axioms LibAccFmCirc.tm_T0
#print axioms LibAccFmCirc.cut_eq
#print axioms LibAccFmCirc.comp_of_forms
