/-
  lib/acc/AccNWPiece.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the substitution of the
  Nisan–Wigderson reconstruction and its value. For output position i of the explicit generator G = nwG f q kk
  (q = n + 1, pi the i-th coefficient list), background z, tail u and guess c, the substitution sig sends a variable
  j < i to the lookup formula of f on the refilled view of S_pj (reading the input only at the agreement points),
  j = i to the constant c and j > i to the constant bit u_j. On the layout seed lay y z its value at y is the bit j of
  the hybrid word tk i (G s) ++ c :: dp (i+1) u (sig_ev), so the reconstruction formula predF c (subA sig D) computes the
  next-bit predictor on that seed (recon_pred), and the predictor test of AccPrgLink is beq' F(y) (f y) (T_lay, cr_eq).
    bt_nil, bt_dp, bt_app_left, bt_app_right, len_tk, bt_tk, ntL, bt_mpN    list bits
    Gn, pp, hJ, aJ, sig, wL, sig_ev, gen_self, recon_pred, Tn, T_lay, cr_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWView

namespace LibAccNWPiece
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccAFTable LibAccPrgTable LibAccNWRecon LibAccNWAssemble
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccPrgHybStr LibAccPrgNextBit LibAccPrgLink LibAccNWGen LibAccNWSeed LibAccNWRecount LibAccNWView

theorem bt_nil : ∀ k : Nat, bt k [] = false
  | 0 => rfl
  | _ + 1 => rfl

theorem bt_dp : ∀ (a : Nat) (u : List Bool) (k : Nat), bt k (dp a u) = bt (a + k) u
  | 0, u, k => by rw [Nat.zero_add]; rfl
  | a + 1, [], k => by
    show bt k [] = bt (a + 1 + k) []
    rw [bt_nil, bt_nil]
  | a + 1, _ :: u, k => by
    show bt k (dp a u) = bt (a + 1 + k) (_ :: u)
    rw [Nat.add_right_comm a 1 k]
    exact bt_dp a u k

theorem bt_app_left : ∀ (P W : List Bool) (j : Nat), j < P.length → bt j (P ++ W) = bt j P
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: P, W, j + 1, h => bt_app_left P W j (Nat.lt_of_succ_lt_succ h)

theorem bt_app_right : ∀ (P W : List Bool) (t : Nat), bt (P.length + t) (P ++ W) = bt t W
  | [], W, t => by show bt (0 + t) W = bt t W; rw [Nat.zero_add]
  | b :: P, W, t => by
    show bt ((P.length + 1) + t) (b :: (P ++ W)) = bt t W
    rw [Nat.add_right_comm]
    exact bt_app_right P W t

theorem len_tk : ∀ (i : Nat) (X : List Bool), i ≤ X.length → (tk i X).length = i
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, _ :: X, h => congrArg (· + 1) (len_tk i X (Nat.le_of_succ_le_succ h))

theorem bt_tk : ∀ (i : Nat) (X : List Bool) (j : Nat), j < i → bt j (tk i X) = bt j X
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | i + 1, _ :: X, j + 1, h => bt_tk i X j (Nat.lt_of_succ_lt_succ h)

def ntL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | p :: _, 0 => p
  | _ :: l, j + 1 => ntL l j

theorem bt_mpN (g : List Nat → Bool) : ∀ (l : List (List Nat)) (j : Nat), j < l.length → bt j (mpN g l) = g (ntL l j)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => bt_mpN g l j (Nat.lt_of_succ_lt_succ h)

variable (n : Nat) (f : List Bool → Bool) (kk : Nat)

def Gn (s : List Bool) : List Bool := nwG f (n + 1) kk s
def pp (j : Nat) : List Nat := ntL (polys (n + 1) kk) j
def hJ (pi pj : List Nat) (z : List Bool) : List Bool → Bool := fun vals => f (fillQ n pi pj (fun t => bt t z) (rng (n + 1)) vals)
def aJ (pi pj : List Nat) : Nat := (agrQ n pi pj (rng (n + 1))).length

/-- The substitution of the reconstruction. -/
def sig (i : Nat) (c : Bool) (z u : List Bool) (j : Nat) : AF :=
  match Nat.decLt j i with
  | isTrue _ => lkA (aJ n (pp n kk i) (pp n kk j)) (tbl (hJ n f (pp n kk i) (pp n kk j) z) (aJ n (pp n kk i) (pp n kk j)))
      (agrQ n (pp n kk i) (pp n kk j) (rng (n + 1)))
  | isFalse _ => match Nat.decEq j i with
    | isTrue _ => cst c
    | isFalse _ => cst (bt j u)

/-- The hybrid word read by the distinguisher. -/
def wL (i : Nat) (c : Bool) (s u : List Bool) : List Bool := tk i (Gn n f kk s) ++ c :: dp (i + 1) u

theorem len_Gn (s : List Bool) : (Gn n f kk s).length = (n + 1) ^ kk := len_nwG f (n + 1) kk s

theorem gen_at (s : List Bool) (j : Nat) (hj : j < (n + 1) ^ kk) :
    bt j (Gn n f kk s) = f (pick s (setP (n + 1) (pp n kk j))) :=
  bt_mpN _ _ j ((len_polys (n + 1) kk).symm ▸ hj)

/-- **Value of the substitution on a layout seed.** -/
theorem sig_ev (i : Nat) (c : Bool) (z u y : List Bool) (hi : i < (n + 1) ^ kk) (j : Nat) :
    evA (asgB y) (sig n f kk i c z u j) = bt j (wL n f kk i c (lay n (pp n kk i) y z) u) := by
  have hle : i ≤ (Gn n f kk (lay n (pp n kk i) y z)).length := (len_Gn n f kk _).symm ▸ Nat.le_of_lt hi
  have hlt : (tk i (Gn n f kk (lay n (pp n kk i) y z))).length = i := len_tk i _ hle
  unfold sig
  cases hd : Nat.decLt j i with
  | isTrue hj =>
    show evA (asgB y) (lkA _ _ _) = _
    rw [lk_sigma_ev (asgB y) (aJ n (pp n kk i) (pp n kk j)) (agrQ n (pp n kk i) (pp n kk j) (rng (n + 1))) rfl]
    show f (fillQ n (pp n kk i) (pp n kk j) (fun t => bt t z) (rng (n + 1)) (valsN (asgB y) (agrQ n (pp n kk i) (pp n kk j) (rng (n + 1))))) = _
    rw [← pick_lay_other]
    show _ = bt j (tk i (Gn n f kk (lay n (pp n kk i) y z)) ++ c :: dp (i + 1) u)
    rw [bt_app_left _ _ j (hlt.symm ▸ hj), bt_tk i _ j hj, gen_at n f kk _ j (Nat.lt_trans hj hi)]
  | isFalse hj =>
    cases hd2 : Nat.decEq j i with
    | isTrue e =>
      show evA (asgB y) (cst c) = _
      rw [ev_cst, e]
      have h0 := bt_app_right (tk i (Gn n f kk (lay n (pp n kk i) y z))) (c :: dp (i + 1) u) 0
      rw [hlt] at h0
      exact h0.symm
    | isFalse ne =>
      show evA (asgB y) (cst (bt j u)) = _
      rw [ev_cst]
      have hij : i + 1 ≤ j := Nat.lt_of_le_of_ne (Nat.ge_of_not_lt hj) (fun h => ne h.symm)
      match Nat.le.dest hij with
      | ⟨k, hk⟩ =>
        have h0 := bt_app_right (tk i (Gn n f kk (lay n (pp n kk i) y z))) (c :: dp (i + 1) u) (k + 1)
        rw [hlt] at h0
        have e : i + (k + 1) = j := (Nat.add_right_comm i 1 k ▸ (Nat.add_assoc i 1 k).symm ▸ rfl : i + (k + 1) = i + 1 + k).trans hk
        rw [e] at h0
        exact ((hk ▸ bt_dp (i + 1) u k).symm).trans h0.symm

/-- **On its own position the generator outputs f of the input.** -/
theorem gen_self (i : Nat) (z y : List Bool) (hi : i < (n + 1) ^ kk) (hy : y.length = n + 1) :
    bt i (Gn n f kk (lay n (pp n kk i) y z)) = f y := by
  rw [gen_at n f kk _ i hi, pick_lay_self n _ y z hy]

/-- **The reconstruction formula computes the predictor.** -/
theorem recon_pred (D : AF) (i : Nat) (c : Bool) (z u y : List Bool) (hi : i < (n + 1) ^ kk) :
    evA (asgB y) (predF c (subA (sig n f kk i c z u) D)) =
      pred (evA (asgB (wL n f kk i false (lay n (pp n kk i) y z) u)) D)
        (evA (asgB (wL n f kk i true (lay n (pp n kk i) y z) u)) D) c := by
  rw [recon_val (asgB y) c _ D (asgB (wL n f kk i c (lay n (pp n kk i) y z) u))
    (fun j => (sig_ev n f kk i c z u y hi j).trans (projB_bt j _).symm)]
  cases c <;> rfl

/-- The predictor test of the hybrid argument. -/
def Tn (D : AF) (i : Nat) (s u : List Bool) (c : Bool) : Bool :=
  beq' (pred (fD (Gn n f kk) (fun L => evA (asgB L) D) i s false (dp (i + 1) u))
    (fD (Gn n f kk) (fun L => evA (asgB L) D) i s true (dp (i + 1) u)) c) (bt i (Gn n f kk s))

theorem T_lay (D : AF) (i : Nat) (c : Bool) (z u y : List Bool) (hi : i < (n + 1) ^ kk) (hy : y.length = n + 1) :
    Tn n f kk D i (lay n (pp n kk i) y z) u c = beq' (evA (asgB y) (predF c (subA (sig n f kk i c z u) D))) (f y) := by
  rw [recon_pred n f kk D i c z u y hi, ← gen_self n f kk i z y hi hy]
  rfl

theorem cr_eq (D : AF) (r m i : Nat) :
    Cr (Gn n f kk) (fun L => evA (asgB L) D) r m i =
      sumS (fun s => sumS (fun u => bv (Tn n f kk D i s u false) + bv (Tn n f kk D i s u true)) (cube m)) (cube r) := rfl

end LibAccNWPiece

#print axioms LibAccNWPiece.bt_nil
#print axioms LibAccNWPiece.bt_dp
#print axioms LibAccNWPiece.bt_app_left
#print axioms LibAccNWPiece.bt_app_right
#print axioms LibAccNWPiece.len_tk
#print axioms LibAccNWPiece.bt_tk
#print axioms LibAccNWPiece.bt_mpN
#print axioms LibAccNWPiece.len_Gn
#print axioms LibAccNWPiece.gen_at
#print axioms LibAccNWPiece.sig_ev
#print axioms LibAccNWPiece.gen_self
#print axioms LibAccNWPiece.recon_pred
#print axioms LibAccNWPiece.T_lay
#print axioms LibAccNWPiece.cr_eq
