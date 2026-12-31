/-
  T330 piece 3339. found/Pnp3339 -- H67 route (i), MagU piece U3c-6d-3b: the layout read from the input.
  The decider input is z = enc x s: x carries n, L and the table (read by nx, Lx, Tx), s is the seed. The layout
  functions read n and L from the first field fE z and compute the parameters of exists_goodP (Pnp3335) as
  polynomials in n and L, cut below |tl z| (cut, cut_le) so that every size bound holds on any nonempty input. On
  the laid-out inputs enc x s with |s| = mL x every cut is exact (cut_eq: every value is at most the first term of the
  seed length sdLen, val_le), so all layout equations of exists_goodP hold and a good seed exists (layout_ex). The
  only hypotheses left are on x (n, L, the table and its no-small-circuit condition) and the round-count equation hjz.
    * cut, cut_le, cut_eq, len_tl_ge, enc_tl, le_mul_l, one_le_kk, vA, val_le, w_le, wd_le, k_le, ad_le, a_le, AzL, AdzL, wzL, wdzL, azL, KzL,
      TzL, nZ, LZ, mzL, hzL, mL, layout_ex.
  CIC dependence: none.
-/
import found.Pnp3335
import found.Pnp2457
namespace Found.Pnp3339
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp3333 (sdLen)
open Found.Pnp3335 (pJ pHH pKK)
open Found.Owf9 (tl)
open Found.Owf37 (tk)
open Found.Owf219 (fE sE fE_enc)

/-- the value v cut below |tl z|. -/
def cut (z : List Bool) (v : Nat) : Nat := (tk (tl z).length (tr v)).length

theorem cut_le (z : List Bool) (v : Nat) : cut z v <= (tl z).length := Found.Pnp2457.tk_le _ _

theorem cut_eq (z : List Bool) (v : Nat) (h : v <= (tl z).length) : cut z v = v :=
  (congrArg List.length (Found.Pnp2457.tk_big _ (tr v) ((Found.Pnp23.tr_len v).symm ▸ h))).trans (Found.Pnp23.tr_len v)

theorem len_tl_ge : forall (z : List Bool), z.length <= (tl z).length + 1
  | [] => Nat.zero_le _
  | _ :: _ => Nat.le_refl _

theorem enc_tl (x s : List Bool) : s.length <= (tl (enc x s)).length := by
  have h1 : (enc x s).length <= (tl (enc x s)).length + 1 := len_tl_ge _
  rw [Found.Owf140.enc_len] at h1
  have e : (x.length + x.length + 1) + s.length + 1 = x.length + x.length + 2 + s.length := Nat.add_right_comm _ _ _
  have h2 : s.length + 1 <= x.length + x.length + 2 + s.length :=
    Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left s.length (x.length + x.length + 1))) (Nat.le_of_eq e)
  exact Nat.le_of_succ_le_succ (Nat.le_trans h2 h1)

theorem le_mul_l (a b : Nat) (h : 1 <= b) : a <= b * a :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul a).symm) (Nat.mul_le_mul_right a h)

theorem one_le_kk (n L : Nat) : 1 <= pKK n L :=
  Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_add_right (pHH n L) _)

/-- the largest layout value. -/
def vA (n L : Nat) : Nat := pKK n L * ((pJ L + 3) * (42 * L + 2))

theorem val_le (n L : Nat) : vA n L <= sdLen (42 * L + 2) (pKK n L) (pJ L + 3 + 1) := Nat.le_add_right _ _

theorem w_le (n L : Nat) : (pJ L + 3) * (42 * L + 2) <= vA n L := le_mul_l _ _ (one_le_kk n L)

theorem wd_le (L : Nat) : 42 * L + 2 <= (pJ L + 3) * (42 * L + 2) := le_mul_l _ _ (Nat.le_add_left 1 (pJ L + 2))

theorem k_le (L : Nat) : pJ L + 3 <= (pJ L + 3) * (42 * L + 2) := by
  rw [Nat.mul_comm]
  exact le_mul_l _ _ (Nat.le_add_left 1 (42 * L + 1))

theorem ad_le (n L : Nat) : pKK n L * (42 * L + 2) <= vA n L :=
  Nat.mul_le_mul_left (pKK n L) (wd_le L)

theorem a_le (n L : Nat) : pKK n L <= vA n L := by
  rw [vA, Nat.mul_comm]
  exact le_mul_l _ _ (Nat.le_trans (Nat.le_add_left 1 (pJ L + 2)) (k_le L))

section
variable (nx Lx : List Bool -> Nat) (Tx : List Bool -> List Bool)

def nZ (z : List Bool) : Nat := nx (fE z)
def LZ (z : List Bool) : Nat := Lx (fE z)
def AzL (z : List Bool) : Nat := cut z (vA (nZ nx z) (LZ Lx z))
def AdzL (z : List Bool) : Nat := cut z (pKK (nZ nx z) (LZ Lx z) * (42 * LZ Lx z + 2))
def wzL (z : List Bool) : Nat := cut z ((pJ (LZ Lx z) + 3) * (42 * LZ Lx z + 2))
def wdzL (z : List Bool) : Nat := cut z (42 * LZ Lx z + 2)
def azL (z : List Bool) : Nat := cut z (pKK (nZ nx z) (LZ Lx z))
def KzL (z : List Bool) : Nat := cut z (pJ (LZ Lx z) + 3)
def TzL (z : List Bool) : List Bool := Tx (fE z)
def mzL (z : List Bool) : Nat := nZ nx z + 1
def hzL (z : List Bool) : Nat := pHH (nZ nx z) (LZ Lx z)
def mL (x : List Bool) : Nat := sdLen (42 * Lx x + 2) (pKK (nx x) (Lx x)) (pJ (Lx x) + 3 + 1)

/-- **on the laid-out inputs a good seed of length mL x exists.** -/
theorem layout_ex (n L : Nat) (x : List Bool) (hn : nx x = n) (hL : Lx x = L)
    (jl : List Bool -> Nat) (rz : List Bool -> List Bool)
    (hjz : forall s, s.length = mL nx Lx x ->
      jl (Found.Pnp3265.zI (KzL Lx (enc x s) + 1) (TzL Tx (enc x s)) (nZ nx (enc x s)) (LZ Lx (enc x s)) 42 (hzL nx Lx (enc x s))
        (Found.Pnp3314.seedsB (AzL nx Lx (enc x s)) (AdzL nx Lx (enc x s)) (wzL Lx (enc x s)) (wdzL Lx (enc x s)) (azL nx Lx (enc x s))
          (KzL Lx (enc x s) + 1) (sE (enc x s)) []) (rz (enc x s)) (allBits (mzL nx (enc x s)))) = pJ L + 1)
    (hT : pow2 (n + 1) = (Tx x).length)
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length ->
      C.length ≤ 3 + (n + 1 + n) * L + 3 * (n + 1) * (n + 1 + n) ->
      Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ Found.Pnp3127.nthD (Tx x) (Found.Owf295.val y)) :
    Exists fun s : List Bool => s.length = mL nx Lx x /\ Found.Pnp3309.pZ (TzL Tx) (mzL nx) (enc x s) = true /\
      Found.Pnp3318.gZB jl (AzL nx Lx) (AdzL nx Lx) (wzL Lx) (wdzL Lx) (azL nx Lx) (KzL Lx) sE (TzL Tx) (nZ nx) (LZ Lx)
        (fun _ => 42) (hzL nx Lx) rz (mzL nx) (enc x s) = true := by
  have hmx : mL nx Lx x = sdLen (42 * L + 2) (pKK n L) (pJ L + 3 + 1) := by
    show sdLen (42 * Lx x + 2) (pKK (nx x) (Lx x)) (pJ (Lx x) + 3 + 1) = _
    rw [hn, hL]
  have hnz : forall s, nZ nx (enc x s) = n := fun s => (congrArg nx (fE_enc x s)).trans hn
  have hLz : forall s, LZ Lx (enc x s) = L := fun s => (congrArg Lx (fE_enc x s)).trans hL
  have hb : forall s, s.length = mL nx Lx x -> forall v, v <= vA n L -> cut (enc x s) v = v := fun s hs v hv =>
    cut_eq _ v (Nat.le_trans hv (Nat.le_trans (val_le n L) (Nat.le_trans (Nat.le_of_eq (hs.trans hmx).symm) (enc_tl x s))))
  refine Found.Pnp3335.exists_goodP n L jl (AzL nx Lx) (AdzL nx Lx) (wzL Lx) (wdzL Lx) (azL nx Lx) (KzL Lx) sE (TzL Tx)
    (nZ nx) (LZ Lx) (fun _ => 42) (hzL nx Lx) rz (mzL nx) (mL nx Lx) x hmx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    show cut (enc x s) (vA (nZ nx (enc x s)) (LZ Lx (enc x s))) = _
    rw [hnz, hLz]
    exact hb s hs _ (Nat.le_refl _)
  · intro s hs
    show cut (enc x s) (pKK (nZ nx (enc x s)) (LZ Lx (enc x s)) * (42 * LZ Lx (enc x s) + 2)) = _
    rw [hnz, hLz]
    exact hb s hs _ (ad_le n L)
  · intro s hs
    show cut (enc x s) ((pJ (LZ Lx (enc x s)) + 3) * (42 * LZ Lx (enc x s) + 2)) = _
    rw [hLz]
    exact hb s hs _ (w_le n L)
  · intro s hs
    show cut (enc x s) (42 * LZ Lx (enc x s) + 2) = _
    rw [hLz]
    exact hb s hs _ (Nat.le_trans (wd_le L) (w_le n L))
  · intro s hs
    show cut (enc x s) (pKK (nZ nx (enc x s)) (LZ Lx (enc x s))) = _
    rw [hnz, hLz]
    exact hb s hs _ (a_le n L)
  · intro s hs
    show cut (enc x s) (pJ (LZ Lx (enc x s)) + 3) = _
    rw [hLz]
    exact hb s hs _ (Nat.le_trans (k_le L) (w_le n L))
  · intro s _
    exact Found.Owf219.sE_enc x s
  · intro s _
    exact hnz s
  · intro s _
    exact hLz s
  · intro s _
    show pHH (nZ nx (enc x s)) (LZ Lx (enc x s)) = _
    rw [hnz, hLz]
  · intro s _
    show nZ nx (enc x s) + 1 = _
    rw [hnz]
  · intro s hs
    exact hjz s hs
  · intro s _
    show pow2 (nZ nx (enc x s) + 1) = (Tx (fE (enc x s))).length
    rw [hnz, fE_enc]
    exact hT
  · intro s _ C o h1 h2 h3
    show Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ Found.Pnp3127.nthD (Tx (fE (enc x s))) (Found.Owf295.val y)
    rw [fE_enc]
    exact hno C o h1 h2 h3
end

end Found.Pnp3339

#print axioms Found.Pnp3339.cut_le
#print axioms Found.Pnp3339.cut_eq
#print axioms Found.Pnp3339.len_tl_ge
#print axioms Found.Pnp3339.enc_tl
#print axioms Found.Pnp3339.le_mul_l
#print axioms Found.Pnp3339.one_le_kk
#print axioms Found.Pnp3339.val_le
#print axioms Found.Pnp3339.w_le
#print axioms Found.Pnp3339.wd_le
#print axioms Found.Pnp3339.k_le
#print axioms Found.Pnp3339.ad_le
#print axioms Found.Pnp3339.a_le
#print axioms Found.Pnp3339.layout_ex
