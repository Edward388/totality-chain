/-
  lib/acc/AccNWDesThm.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha2): the Nisan–Wigderson
  reconstruction theorem over an ARBITRARY design. A design is a list Ss of M sets of seed positions (each of length q,
  without repetition, below the seed length r) whose pairwise common positions (agrD, AccNWDesSeed) number < a for
  earlier sets. If an AF test D separates the generator nwD f Ss from uniform words by the multiplied margin M·d, some
  AF formula of size ≤ |D| + leaves(D)·5·2^(a−1) + 1 agrees with f on a counted majority of the 2^q inputs (multiplied
  form, no division) — the same chain as AccNWThm with the design as a parameter, so linear-seed designs plug in.
    total_des, adv_fix_des                 advice fixing over the design layout
    nwD, Sj, sigD, wLD, sig_ev_des, gen_self_des, recon_pred_des, TnD, T_lay_des, cr_eq_des, sig_sz_des
    nw_recon_des                           the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWDesSeed

namespace LibAccNWDesThm
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccAFTable LibAccPrgTable LibAccNWRecon LibAccNWAssemble
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccPrgHybStr LibAccPrgNextBit LibAccPrgLink LibAccNWGen
open LibAccNWAvg LibAccNWAdv LibAccNWPiece LibAccNWThm LibAccNWPolys LibAccNWDesSeed

section AdvDes
variable (r m : Nat) (S : List Nat)

/-- **The total over backgrounds, tails and guesses.** -/
theorem total_des (T : List Bool → List Bool → Bool → Bool) :
    sumS (fun z => sumS (fun u => sumS (fun c => cntT (fun y => T (layD r S y z) u c) (cube S.length)) gs) (cube m))
      (cube r) =
    2 ^ S.length * sumS (fun s => sumS (fun u => bv (T s u false) + bv (T s u true)) (cube m)) (cube r) := by
  rw [swap_sum]
  have e1 : ∀ u : List Bool, sumS (fun z => sumS (fun c => cntT (fun y => T (layD r S y z) u c) (cube S.length)) gs)
      (cube r) =
      2 ^ S.length * sumS (fun s => bv (T s u false) + bv (T s u true)) (cube r) := by
    intro u
    rw [swap_sum, sum_pair, recount_des r S (fun s => T s u false), recount_des r S (fun s => T s u true), sumS_add',
      cnt_bridge, cnt_bridge]
    exact (Nat.left_distrib _ _ _).symm
  rw [LibAccFqRounds.sumS_congr e1, sum_mul_l, swap_sum]

/-- **Fixing the advice.** -/
theorem adv_fix_des (T : List Bool → List Bool → Bool → Bool) (X d : Nat)
    (h : X + 2 * d < sumS (fun s => sumS (fun u => bv (T s u false) + bv (T s u true)) (cube m)) (cube r)) :
    ∃ z u c, z ∈ cube r ∧ u ∈ cube m ∧ c ∈ gs ∧
      2 ^ S.length * (X + 2 * d) < 2 ^ r * 2 ^ m * 2 * cntT (fun y => T (layD r S y z) u c) (cube S.length) := by
  let L := 2 ^ r * 2 ^ m * 2
  let B := 2 ^ S.length * (X + 2 * d)
  have hq : 0 < 2 ^ S.length := LibAccEwParam.one_le_pow 2 (by decide) _
  have hS : B < sumS (fun z => sumS (fun u => sumS (fun c => cntT (fun y => T (layD r S y z) u c) (cube S.length)) gs) (cube m))
      (cube r) := by
    rw [total_des]; exact Nat.mul_lt_mul_of_pos_left h hq
  have hL : (cube r).length * ((cube m).length * (gs.length * B)) =
      L * B := by
    rw [LibAccEwAvg.len_cube, LibAccEwAvg.len_cube]
    show 2 ^ r * (2 ^ m * (2 * B)) = 2 ^ r * 2 ^ m * 2 * B
    generalize 2 ^ r = P; generalize 2 ^ m = Q; lib_nat
  have hS' : (cube r).length * ((cube m).length * (gs.length * B)) <
      sumS (fun z => sumS (fun u => sumS (fun c => L * cntT (fun y => T (layD r S y z) u c) (cube S.length)) gs) (cube m))
        (cube r) := by
    rw [hL]
    have e : ∀ z : List Bool, sumS (fun u => sumS (fun c => L * cntT (fun y => T (layD r S y z) u c) (cube S.length)) gs) (cube m) =
        L * sumS (fun u => sumS (fun c => cntT (fun y => T (layD r S y z) u c) (cube S.length)) gs) (cube m) := by
      intro z
      rw [← sum_mul_l]
      exact LibAccFqRounds.sumS_congr (fun u => sum_mul_l _ _ _) _
    rw [LibAccFqRounds.sumS_congr e, sum_mul_l]
    exact Nat.mul_lt_mul_of_pos_left hS (Nat.mul_le_mul (Nat.mul_le_mul (LibAccEwParam.one_le_pow 2 (by decide) _)
      (LibAccEwParam.one_le_pow 2 (by decide) _)) (by decide : 1 ≤ 2))
  match avg_ex _ _ _ hS' with
  | ⟨z, hz, h1⟩ =>
    match avg_ex _ _ _ h1 with
    | ⟨u, hu, h2⟩ =>
      match avg_ex _ _ _ h2 with
      | ⟨c, hc, h3⟩ => exact ⟨z, u, c, hz, hu, hc, h3⟩

end AdvDes

/-- the generator over a design. -/
def nwD (f : List Bool → Bool) (Ss : List (List Nat)) (s : List Bool) : List Bool := mpN (fun S => f (pick s S)) Ss

theorem len_nwD (f : List Bool → Bool) (Ss : List (List Nat)) (s : List Bool) : (nwD f Ss s).length = Ss.length :=
  len_mpN _ Ss

variable (f : List Bool → Bool) (Ss : List (List Nat)) (r : Nat)

def Sj (j : Nat) : List Nat := ntL Ss j

def sigD (i : Nat) (c : Bool) (z u : List Bool) (j : Nat) : AF :=
  match Nat.decLt j i with
  | isTrue _ => lkA (agrD (Sj Ss i) (Sj Ss j)).length
      (tbl (fun vals => f (fillD (Sj Ss i) (fun t => bt t z) (Sj Ss j) vals)) (agrD (Sj Ss i) (Sj Ss j)).length)
      (agrD (Sj Ss i) (Sj Ss j))
  | isFalse _ => match Nat.decEq j i with
    | isTrue _ => cst c
    | isFalse _ => cst (bt j u)

def wLD (i : Nat) (c : Bool) (s u : List Bool) : List Bool := tk i (nwD f Ss s) ++ c :: dp (i + 1) u

theorem gen_at_des (s : List Bool) (j : Nat) (hj : j < Ss.length) : bt j (nwD f Ss s) = f (pick s (Sj Ss j)) :=
  bt_mpN _ _ j hj

theorem sig_ev_des (hr : ∀ j, j < Ss.length → ∀ t, t ∈ Sj Ss j → t < r)
    (i : Nat) (c : Bool) (z u y : List Bool) (hi : i < Ss.length) (j : Nat) :
    evA (asgB y) (sigD f Ss i c z u j) = bt j (wLD f Ss i c (layD r (Sj Ss i) y z) u) := by
  have hle : i ≤ (nwD f Ss (layD r (Sj Ss i) y z)).length := (len_nwD f Ss _).symm ▸ Nat.le_of_lt hi
  have hlt : (tk i (nwD f Ss (layD r (Sj Ss i) y z))).length = i := len_tk i _ hle
  unfold sigD
  cases hd : Nat.decLt j i with
  | isTrue hj =>
    show evA (asgB y) (lkA _ _ _) = _
    rw [lk_sigma_ev (asgB y) (agrD (Sj Ss i) (Sj Ss j)).length (agrD (Sj Ss i) (Sj Ss j)) rfl]
    show f (fillD (Sj Ss i) (fun t => bt t z) (Sj Ss j) (valsN (asgB y) (agrD (Sj Ss i) (Sj Ss j)))) = _
    rw [← pick_other_des r (Sj Ss i) (Sj Ss j) y z (hr j (Nat.lt_trans hj hi))]
    show _ = bt j (tk i (nwD f Ss (layD r (Sj Ss i) y z)) ++ c :: dp (i + 1) u)
    rw [bt_app_left _ _ j (hlt.symm ▸ hj), bt_tk i _ j hj, gen_at_des f Ss _ j (Nat.lt_trans hj hi)]
  | isFalse hj =>
    cases hd2 : Nat.decEq j i with
    | isTrue e =>
      show evA (asgB y) (cst c) = _
      rw [ev_cst, e]
      have h0 := bt_app_right (tk i (nwD f Ss (layD r (Sj Ss i) y z))) (c :: dp (i + 1) u) 0
      rw [hlt] at h0
      exact h0.symm
    | isFalse ne =>
      show evA (asgB y) (cst (bt j u)) = _
      rw [ev_cst]
      have hij : i + 1 ≤ j := Nat.lt_of_le_of_ne (Nat.ge_of_not_lt hj) (fun h => ne h.symm)
      match Nat.le.dest hij with
      | ⟨k, hk⟩ =>
        have h0 := bt_app_right (tk i (nwD f Ss (layD r (Sj Ss i) y z))) (c :: dp (i + 1) u) (k + 1)
        rw [hlt] at h0
        have e : i + (k + 1) = j := (Nat.add_right_comm i 1 k ▸ (Nat.add_assoc i 1 k).symm ▸ rfl : i + (k + 1) = i + 1 + k).trans hk
        rw [e] at h0
        exact ((hk ▸ bt_dp (i + 1) u k).symm).trans h0.symm

theorem gen_self_des (i : Nat) (hr : ∀ t, t ∈ Sj Ss i → t < r) (hN : Nd (Sj Ss i)) (z y : List Bool)
    (hi : i < Ss.length) (hy : y.length = (Sj Ss i).length) :
    bt i (nwD f Ss (layD r (Sj Ss i) y z)) = f y := by
  rw [gen_at_des f Ss _ i hi, pick_self_des r _ y z hr hN hy]

theorem recon_pred_des (hr : ∀ j, j < Ss.length → ∀ t, t ∈ Sj Ss j → t < r)
    (D : AF) (i : Nat) (c : Bool) (z u y : List Bool) (hi : i < Ss.length) :
    evA (asgB y) (predF c (subA (sigD f Ss i c z u) D)) =
      pred (evA (asgB (wLD f Ss i false (layD r (Sj Ss i) y z) u)) D)
        (evA (asgB (wLD f Ss i true (layD r (Sj Ss i) y z) u)) D) c := by
  rw [recon_val (asgB y) c _ D (asgB (wLD f Ss i c (layD r (Sj Ss i) y z) u))
    (fun j => (sig_ev_des f Ss r hr i c z u y hi j).trans (LibAccNWSeed.projB_bt j _).symm)]
  cases c <;> rfl

def TnD (D : AF) (i : Nat) (s u : List Bool) (c : Bool) : Bool :=
  beq' (pred (fD (nwD f Ss) (fun L => evA (asgB L) D) i s false (dp (i + 1) u))
    (fD (nwD f Ss) (fun L => evA (asgB L) D) i s true (dp (i + 1) u)) c) (bt i (nwD f Ss s))

theorem cr_eq_des (D : AF) (r' m i : Nat) :
    Cr (nwD f Ss) (fun L => evA (asgB L) D) r' m i =
      sumS (fun s => sumS (fun u => bv (TnD f Ss D i s u false) + bv (TnD f Ss D i s u true)) (cube m)) (cube r') := rfl

theorem sig_sz_des (a : Nat) (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (i : Nat) (c : Bool) (z u : List Bool) (hi : i < Ss.length) (j : Nat) :
    szA (sigD f Ss i c z u j) ≤ 5 * 2 ^ (a - 1) := by
  unfold sigD
  cases hd : Nat.decLt j i with
  | isTrue hj => show szA (lkA _ _ _) ≤ _; exact lk_sigma_sz a _ (hI j i hj hi) _ _
  | isFalse _ =>
    cases Nat.decEq j i with
    | isTrue _ => show szA (cst c) ≤ _; rw [sz_cst]; exact five_pow a
    | isFalse _ => show szA (cst (bt j u)) ≤ _; rw [sz_cst]; exact five_pow a

/-- **The Nisan–Wigderson reconstruction over an arbitrary design.** -/
theorem nw_recon_des (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hgap : 2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length) + Ss.length * d <
      2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r)) :
    ∃ F : AF, szA F ≤ szA D + lvA D * (5 * 2 ^ (a - 1)) + 1 ∧
      2 ^ q * (2 ^ r * 2 ^ Ss.length + 2 * d) <
        2 ^ r * 2 ^ Ss.length * 2 * cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) := by
  have hG : ∀ s : List Bool, s.length = r → (nwD f Ss s).length = Ss.length := fun s _ => len_nwD f Ss s
  have hr : ∀ j, j < Ss.length → ∀ t, t ∈ Sj Ss j → t < r := fun j hj => (hS j hj).2.2
  match prg_hyb_up (nwD f Ss) (fun L => evA (asgB L) D) _ _ d hG hgap with
  | ⟨i, hi, hgi⟩ =>
    have h2 := prg_pred (nwD f Ss) (fun L => evA (asgB L) D) _ _ i d hG hi hgi
    rw [cr_eq_des] at h2
    have hq := (hS i hi).1
    match adv_fix_des r Ss.length (Sj Ss i) (fun s u c => TnD f Ss D i s u c) _ d h2 with
    | ⟨z, u, c, _, _, _, h3⟩ =>
      refine ⟨predF c (subA (sigD f Ss i c z u) D), recon_size a c _ D (sig_sz_des f Ss a hI i c z u hi), ?_⟩
      have e : cntT (fun y => TnD f Ss D i (layD r (Sj Ss i) y z) u c) (cube (Sj Ss i).length) =
          cntT (fun y => beq' (evA (asgB y) (predF c (subA (sigD f Ss i c z u) D))) (f y)) (cube (Sj Ss i).length) :=
        cnt_congr _ _ _ (fun y hy => by
          show beq' (pred _ _ c) _ = _
          rw [recon_pred_des f Ss r hr D i c z u y hi, gen_self_des f Ss r i (hr i hi) (hS i hi).2.1 z y hi hy]
          rfl)
      rw [e, hq] at h3
      exact h3

end LibAccNWDesThm

#print axioms LibAccNWDesThm.total_des
#print axioms LibAccNWDesThm.adv_fix_des
#print axioms LibAccNWDesThm.len_nwD
#print axioms LibAccNWDesThm.gen_at_des
#print axioms LibAccNWDesThm.sig_ev_des
#print axioms LibAccNWDesThm.gen_self_des
#print axioms LibAccNWDesThm.recon_pred_des
#print axioms LibAccNWDesThm.cr_eq_des
#print axioms LibAccNWDesThm.sig_sz_des
#print axioms LibAccNWDesThm.nw_recon_des
