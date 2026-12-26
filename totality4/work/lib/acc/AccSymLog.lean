/-
  lib/acc/AccSymLog.lean — T46 shared library, P vs NP cell 5' (round 1216, W66fixlog).
  gates_log: every depth-2 circuit of s standard MOD_6 gates on n inputs (any weights, any top phi) computing the
  second count bit has n <= 5 * 6^s. Proof: colour positions by each gate's weight mod 6 (clsM, sum_cls, pig6); with
  n >= 5 * 6^s + 1 some six positions share every colour (find6, tk), and on those six ones the circuit cannot tell
  the input from the all-zero input (sym_subM, cntW_colM), while the second count bit differs.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymSub
namespace LibAccSymLog
open LibMod (md dv)
open LibAccB2Walsh (par cntB)
open LibAccXm6W (cntW gW cntGW allW)
open LibAccXm6Sep (ch2)
open LibAccE2Polar (e2)
open LibAccSqAdd (wAt)
open LibAccSymSub (getB zeros_cntW)
open LibAccSymFail (par6 tri6 lenRep cntB_rep)

theorem getB_nil : ∀ i : Nat, getB [] i = false
  | 0 => rfl
  | _ + 1 => rfl

theorem wAt_nil : ∀ i : Nat, wAt [] i = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem and_l : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem and_r : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem beq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

/-- Mod-6 colour class: y gets weight v (mod 6) from the gate ws on its ones. -/
def ColM (ws : List Nat) (y : List Bool) (v : Nat) : Prop := ∀ i, getB y i = true → md 6 (wAt ws i) = v

theorem cntW_colM : ∀ (ws : List Nat) (y : List Bool) (v : Nat), ws.length = y.length → ColM ws y v →
    ∃ t, cntW ws y = v * cntB y + 6 * t
  | [], [], _, _, _ => ⟨0, rfl⟩
  | [], _ :: _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: ws, false :: y, v, h, hc => cntW_colM ws y v (Nat.succ.inj h) (fun i hi => hc (i + 1) hi)
  | w :: ws, true :: y, v, h, hc => by
    obtain ⟨t, ht⟩ := cntW_colM ws y v (Nat.succ.inj h) (fun i hi => hc (i + 1) hi)
    have hw : md 6 w = v := hc 0 rfl
    have hw2 : w = 6 * dv 6 w + v := by rw [← hw]; exact LibMod.spec 6 w
    refine ⟨dv 6 w + t, ?_⟩
    show w + cntW ws y = v * (cntB y + 1) + 6 * (dv 6 w + t)
    rw [ht]
    generalize dv 6 w = q at hw2 ⊢
    rw [hw2]
    generalize cntB y = k
    lib_nat

def allColM (n : Nat) (y : List Bool) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => ws.length = n ∧ (∃ v, ColM ws y v) ∧ allColM n y G

theorem cnt_eqM (n : Nat) (y : List Bool) (hy : y.length = n) (h6 : cntB y = 6) :
    ∀ G, allColM n y G → cntGW G y = cntGW G (List.replicate n false)
  | [], _ => rfl
  | (ws, c) :: G, h => by
    obtain ⟨v, hv⟩ := h.2.1
    have ih := cnt_eqM n y hy h6 G h.2.2
    obtain ⟨t, ht⟩ := cntW_colM ws y v (by rw [h.1, hy]) hv
    have hg : gW ws c y = gW ws c (List.replicate n false) := by
      unfold gW
      rw [ht, h6, zeros_cntW, Nat.zero_add,
        show v * 6 + 6 * t + c = c + 6 * (v + t) by generalize v = a; generalize t = b; lib_nat,
        LibAccB2Walsh.par_add c (6 * (v + t)), par6 (v + t), tri6]
      cases par c <;> rfl
    show cond (gW ws c y) (cntGW G y + 1) (cntGW G y) =
      cond (gW ws c (List.replicate n false)) (cntGW G (List.replicate n false) + 1) (cntGW G (List.replicate n false))
    rw [ih, hg]

theorem sym_subM (n : Nat) (G : List (List Nat × Nat)) (y : List Bool) (hy : y.length = n) (h6 : cntB y = 6)
    (hG : allColM n y G) (φ : Nat → Bool) (hc : ∀ x : List Bool, x.length = n → φ (cntGW G x) = e2 x) : False := by
  have hz : (List.replicate n false).length = n := lenRep false n
  have h1 := hc y hy
  have h2 := hc _ hz
  rw [cnt_eqM n y hy h6 G hG, h2] at h1
  have ez : e2 (List.replicate n false) = false := by
    show par (ch2 (cntB (List.replicate n false))) = false
    rw [cntB_rep]; rfl
  have ey : e2 y = true := by
    show par (ch2 (cntB y)) = true
    rw [h6]; rfl
  rw [ez, ey] at h1
  exact Bool.noConfusion h1

/-- Positions of P with weight class v (mod 6) under ws (positions past ws have weight 0). -/
def clsM : List Nat → List Bool → Nat → List Bool
  | [], [], _ => []
  | [], b :: P, v => (b && Nat.beq 0 v) :: clsM [] P v
  | _ :: _, [], _ => []
  | w :: ws, b :: P, v => (b && Nat.beq (md 6 w) v) :: clsM ws P v

theorem len_cls : ∀ (ws : List Nat) (P : List Bool) (v : Nat), (clsM ws P v).length = P.length
  | [], [], _ => rfl
  | [], _ :: P, v => by show (clsM [] P v).length + 1 = P.length + 1; rw [len_cls [] P v]
  | _ :: _, [], _ => rfl
  | _ :: ws, _ :: P, v => by show (clsM ws P v).length + 1 = P.length + 1; rw [len_cls ws P v]

theorem sub_cls : ∀ (ws : List Nat) (P : List Bool) (v i : Nat), getB (clsM ws P v) i = true → getB P i = true
  | [], [], _, i, h => by rw [show clsM [] [] _ = [] from rfl, getB_nil] at h; exact h
  | [], b :: _, v, 0, h => and_l b _ h
  | [], _ :: P, v, i + 1, h => sub_cls [] P v i h
  | _ :: _, [], _, i, h => by rw [show clsM (_ :: _) [] _ = [] from rfl, getB_nil] at h; exact h
  | _ :: _, b :: _, _, 0, h => and_l b _ h
  | _ :: ws, _ :: P, v, i + 1, h => sub_cls ws P v i h

theorem col_cls : ∀ (ws : List Nat) (P : List Bool) (v i : Nat), getB (clsM ws P v) i = true → md 6 (wAt ws i) = v
  | [], [], _, i, h => by rw [show clsM [] [] _ = [] from rfl, getB_nil] at h; exact Bool.noConfusion h
  | [], b :: _, v, 0, h => beq_eq 0 v (and_r b _ h)
  | [], _ :: P, v, i + 1, h => col_cls [] P v i h
  | _ :: _, [], _, i, h => by rw [show clsM (_ :: _) [] _ = [] from rfl, getB_nil] at h; exact Bool.noConfusion h
  | w :: _, b :: _, v, 0, h => beq_eq (md 6 w) v (and_r b _ h)
  | _ :: ws, _ :: P, v, i + 1, h => col_cls ws P v i h

theorem cntB_cons (b : Bool) (L : List Bool) : cntB (b :: L) = cond b 1 0 + cntB L := by
  cases b
  · exact (Nat.zero_add _).symm
  · exact Nat.add_comm _ _

theorem not_lt6 (r : Nat) (h : r + 6 < 6) : False :=
  Nat.not_succ_le_zero r (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
    (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))))

theorem onehot : ∀ (r : Nat), r < 6 → ∀ b : Bool, cond (b && Nat.beq r 0) 1 0 + cond (b && Nat.beq r 1) 1 0 + cond (b && Nat.beq r 2) 1 0 + cond (b && Nat.beq r 3) 1 0 + cond (b && Nat.beq r 4) 1 0 + cond (b && Nat.beq r 5) 1 0 = cond b 1 0
  | 0, _, b => by cases b <;> rfl
  | 1, _, b => by cases b <;> rfl
  | 2, _, b => by cases b <;> rfl
  | 3, _, b => by cases b <;> rfl
  | 4, _, b => by cases b <;> rfl
  | 5, _, b => by cases b <;> rfl
  | r + 6, h, _ => absurd h (not_lt6 r)

theorem sum_cls : ∀ (ws : List Nat) (P : List Bool), cntB P = cntB (clsM ws P 0) + cntB (clsM ws P 1) + cntB (clsM ws P 2) + cntB (clsM ws P 3) + cntB (clsM ws P 4) + cntB (clsM ws P 5)
  | [], [] => rfl
  | [], b :: P => by
    show cntB (b :: P) = cntB ((b && Nat.beq 0 0) :: clsM [] P 0) + cntB ((b && Nat.beq 0 1) :: clsM [] P 1) + cntB ((b && Nat.beq 0 2) :: clsM [] P 2) + cntB ((b && Nat.beq 0 3) :: clsM [] P 3) + cntB ((b && Nat.beq 0 4) :: clsM [] P 4) + cntB ((b && Nat.beq 0 5) :: clsM [] P 5)
    rw [cntB_cons b P, cntB_cons (b && Nat.beq 0 0) (clsM [] P 0), cntB_cons (b && Nat.beq 0 1) (clsM [] P 1), cntB_cons (b && Nat.beq 0 2) (clsM [] P 2), cntB_cons (b && Nat.beq 0 3) (clsM [] P 3), cntB_cons (b && Nat.beq 0 4) (clsM [] P 4), cntB_cons (b && Nat.beq 0 5) (clsM [] P 5), sum_cls [] P]
    have e := onehot 0 (Nat.zero_lt_succ 5) b
    rw [← e]
    generalize cond (b && Nat.beq 0 0) 1 0 = a0
    generalize cond (b && Nat.beq 0 1) 1 0 = a1
    generalize cond (b && Nat.beq 0 2) 1 0 = a2
    generalize cond (b && Nat.beq 0 3) 1 0 = a3
    generalize cond (b && Nat.beq 0 4) 1 0 = a4
    generalize cond (b && Nat.beq 0 5) 1 0 = a5
    generalize cntB (clsM [] P 0) = c0
    generalize cntB (clsM [] P 1) = c1
    generalize cntB (clsM [] P 2) = c2
    generalize cntB (clsM [] P 3) = c3
    generalize cntB (clsM [] P 4) = c4
    generalize cntB (clsM [] P 5) = c5
    lib_nat
  | _ :: _, [] => rfl
  | w :: ws, b :: P => by
    show cntB (b :: P) = cntB ((b && Nat.beq (md 6 w) 0) :: clsM ws P 0) + cntB ((b && Nat.beq (md 6 w) 1) :: clsM ws P 1) + cntB ((b && Nat.beq (md 6 w) 2) :: clsM ws P 2) + cntB ((b && Nat.beq (md 6 w) 3) :: clsM ws P 3) + cntB ((b && Nat.beq (md 6 w) 4) :: clsM ws P 4) + cntB ((b && Nat.beq (md 6 w) 5) :: clsM ws P 5)
    rw [cntB_cons b P, cntB_cons (b && Nat.beq (md 6 w) 0) (clsM ws P 0), cntB_cons (b && Nat.beq (md 6 w) 1) (clsM ws P 1), cntB_cons (b && Nat.beq (md 6 w) 2) (clsM ws P 2), cntB_cons (b && Nat.beq (md 6 w) 3) (clsM ws P 3), cntB_cons (b && Nat.beq (md 6 w) 4) (clsM ws P 4), cntB_cons (b && Nat.beq (md 6 w) 5) (clsM ws P 5), sum_cls ws P]
    have e := onehot (md 6 w) (LibMod.md_lt (Nat.zero_lt_succ 5) w) b
    rw [← e]
    generalize cond (b && Nat.beq (md 6 w) 0) 1 0 = a0
    generalize cond (b && Nat.beq (md 6 w) 1) 1 0 = a1
    generalize cond (b && Nat.beq (md 6 w) 2) 1 0 = a2
    generalize cond (b && Nat.beq (md 6 w) 3) 1 0 = a3
    generalize cond (b && Nat.beq (md 6 w) 4) 1 0 = a4
    generalize cond (b && Nat.beq (md 6 w) 5) 1 0 = a5
    generalize cntB (clsM ws P 0) = c0
    generalize cntB (clsM ws P 1) = c1
    generalize cntB (clsM ws P 2) = c2
    generalize cntB (clsM ws P 3) = c3
    generalize cntB (clsM ws P 4) = c4
    generalize cntB (clsM ws P 5) = c5
    lib_nat

theorem pig6 (f : Nat → Nat) (m : Nat) (h : 6 * m + 1 ≤ f 0 + f 1 + f 2 + f 3 + f 4 + f 5) : ∃ v, m + 1 ≤ f v := by
  match Nat.lt_or_ge m (f 0) with
  | Or.inl h0 => exact ⟨0, h0⟩
  | Or.inr g0 =>
  match Nat.lt_or_ge m (f 1) with
  | Or.inl h1 => exact ⟨1, h1⟩
  | Or.inr g1 =>
  match Nat.lt_or_ge m (f 2) with
  | Or.inl h2 => exact ⟨2, h2⟩
  | Or.inr g2 =>
  match Nat.lt_or_ge m (f 3) with
  | Or.inl h3 => exact ⟨3, h3⟩
  | Or.inr g3 =>
  match Nat.lt_or_ge m (f 4) with
  | Or.inl h4 => exact ⟨4, h4⟩
  | Or.inr g4 =>
  match Nat.lt_or_ge m (f 5) with
  | Or.inl h5 => exact ⟨5, h5⟩
  | Or.inr g5 =>
  have hs : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 ≤ m + m + m + m + m + m :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add g0 g1) g2) g3) g4) g5
  have e : m + m + m + m + m + m = 6 * m := by generalize m = a; lib_nat
  rw [e] at hs
  exact absurd (Nat.le_trans h hs) (Nat.not_succ_le_self (6 * m))

/-- The first k ones of P. -/
def tk : List Bool → Nat → List Bool
  | [], _ => []
  | _ :: P, 0 => false :: tk P 0
  | false :: P, k + 1 => false :: tk P (k + 1)
  | true :: P, k + 1 => true :: tk P k

theorem len_tk : ∀ (P : List Bool) (k : Nat), (tk P k).length = P.length
  | [], _ => rfl
  | _ :: P, 0 => by show (tk P 0).length + 1 = P.length + 1; rw [len_tk P 0]
  | false :: P, k + 1 => by show (tk P (k + 1)).length + 1 = P.length + 1; rw [len_tk P (k + 1)]
  | true :: P, k + 1 => by show (tk P k).length + 1 = P.length + 1; rw [len_tk P k]

theorem le_tk : ∀ (P : List Bool) (k i : Nat), getB (tk P k) i = true → getB P i = true
  | [], _, i, h => by rw [show tk [] _ = [] from rfl, getB_nil] at h; exact h
  | _ :: _, 0, 0, h => Bool.noConfusion (show false = true from h)
  | _ :: P, 0, i + 1, h => le_tk P 0 i h
  | false :: _, _ + 1, 0, h => h
  | false :: P, k + 1, i + 1, h => le_tk P (k + 1) i h
  | true :: _, _ + 1, 0, _ => rfl
  | true :: P, k, i + 1, h => by
    cases k with
    | zero => exact le_tk P 0 i h
    | succ k => exact le_tk P k i h

theorem cnt_tk : ∀ (P : List Bool) (k : Nat), k ≤ cntB P → cntB (tk P k) = k
  | [], 0, _ => rfl
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: P, 0, _ => cnt_tk P 0 (Nat.zero_le _)
  | false :: P, k + 1, h => cnt_tk P (k + 1) h
  | true :: P, k + 1, h => by
    show cntB (tk P k) + 1 = k + 1
    rw [cnt_tk P k (Nat.le_of_succ_le_succ h)]

def LeB (y P : List Bool) : Prop := ∀ i, getB y i = true → getB P i = true

theorem find6 (n : Nat) : ∀ G : List (List Nat × Nat), allW n G → ∀ P : List Bool, P.length = n →
    5 * 6 ^ G.length + 1 ≤ cntB P → ∃ y : List Bool, y.length = n ∧ LeB y P ∧ cntB y = 6 ∧ allColM n y G
  | [], _, P, hP, h => ⟨tk P 6, by rw [len_tk, hP], le_tk P 6, cnt_tk P 6 h, trivial⟩
  | (ws, c) :: G, hG, P, hP, h => by
    have e : 5 * 6 ^ ((ws, c) :: G).length + 1 = 6 * (5 * 6 ^ G.length) + 1 := by
      show 5 * 6 ^ (G.length + 1) + 1 = _
      rw [Nat.pow_succ]
      generalize 6 ^ G.length = p
      lib_nat
    rw [e, sum_cls ws P] at h
    obtain ⟨v, hv⟩ := pig6 (fun v => cntB (clsM ws P v)) (5 * 6 ^ G.length) h
    obtain ⟨y, hy, hle, h6, hcol⟩ := find6 n G hG.2 (clsM ws P v) (by rw [len_cls, hP]) hv
    exact ⟨y, hy, fun i hi => sub_cls ws P v i (hle i hi), h6, hG.1,
      ⟨v, fun i hi => col_cls ws P v i (hle i hi)⟩, hcol⟩

/-- **gates_log (W66fixlog).** Every depth-2 circuit of s standard MOD_6 gates on n inputs (any weights, any top)
    that computes the second count bit has n <= 5 * 6^s, i.e. s >= log_6(n/5). -/
theorem gates_log (n : Nat) (G : List (List Nat × Nat)) (hG : allW n G) (φ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → φ (cntGW G x) = e2 x) : n ≤ 5 * 6 ^ G.length :=
  match Nat.lt_or_ge n (5 * 6 ^ G.length + 1) with
  | Or.inl h => Nat.le_of_lt_succ h
  | Or.inr h => by
    have hc1 : cntB (List.replicate n true) = n := cntB_rep n true
    have h' : 5 * 6 ^ G.length + 1 ≤ cntB (List.replicate n true) := by rw [hc1]; exact h
    obtain ⟨y, hy, _, h6, hcol⟩ := find6 n G hG (List.replicate n true) (lenRep true n) h'
    exact absurd (sym_subM n G y hy h6 hcol φ hc) (fun f => f)

end LibAccSymLog

#print axioms LibAccSymLog.gates_log
#print axioms LibAccSymLog.find6
#print axioms LibAccSymLog.sym_subM
#print axioms LibAccSymLog.cnt_eqM
#print axioms LibAccSymLog.cntW_colM
#print axioms LibAccSymLog.sum_cls
#print axioms LibAccSymLog.pig6
#print axioms LibAccSymLog.onehot
#print axioms LibAccSymLog.cnt_tk
#print axioms LibAccSymLog.le_tk
#print axioms LibAccSymLog.len_tk
#print axioms LibAccSymLog.sub_cls
#print axioms LibAccSymLog.col_cls
#print axioms LibAccSymLog.len_cls
#print axioms LibAccSymLog.cntB_cons
#print axioms LibAccSymLog.not_lt6
#print axioms LibAccSymLog.beq_eq
#print axioms LibAccSymLog.and_l
#print axioms LibAccSymLog.and_r
#print axioms LibAccSymLog.getB_nil
#print axioms LibAccSymLog.wAt_nil
