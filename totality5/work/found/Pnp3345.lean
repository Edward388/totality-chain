/-
  T330 piece 3345. found/Pnp3345 -- H67 route (i), MagU piece U3c-6d-3d3: the size bounds of the layout.
  With only |Tx x| <= |x| (the table is part of x), every layout size find_goodSeedC (Pnp3337) bounds on its guard
  set pow2 (mzL z) = |TzL z| is at most |z|: the cut sizes (cut_lez), the bit-cut KzL + 1 (bK_g, since the guard
  forces z to be non-empty), the seed list sE z, and pow2 (mzL z) (mzL z + mzL z + 2) <= |z| (2|z| + 2) (hbm_g);
  |TzL z| + 1 <= |z| + 1 everywhere (hP_g). With nx x, Lx x <= |x| the seed length mL x is at most one fixed
  polynomial BmL in |x| (hmx_g), also at fE w (hm_g).
    * tl_le, cut_lez, tz_le, z_long, bK_g, hbm_g, hP_g, hlen_le, mL_le, hmx_g, hm_g.
  CIC dependence: none.
-/
import found.Pnp3343
import found.Pnp3341
import found.Pnp310
import found.Pnp2442
import found.Pnp3
namespace Found.Pnp3345
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp3335 (pJ pHH pKK)
open Found.Owf219 (fE)
open Found.Owf9 (tl)
open Found.Owf29 (hlen)
open Found.Pnp3339 (cut nZ LZ KzL TzL mzL mL)

theorem tl_le : forall z : List Bool, (tl z).length <= z.length
  | [] => Nat.le_refl _
  | _ :: _ => Nat.le_succ _

theorem cut_lez (z : List Bool) (v : Nat) : cut z v <= z.length := Nat.le_trans (Found.Pnp3339.cut_le z v) (tl_le z)

theorem hlen_le (k : Nat) : hlen k <= k := by
  have h := Found.Owf29.hlen_rlen k
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right (hlen k) (hlen k)) (Nat.le_add_right _ _)) (Nat.le_of_eq h)

section
variable (nx Lx : List Bool -> Nat) (Tx : List Bool -> List Bool) (hTx : forall x, (Tx x).length <= x.length)
include hTx

theorem tz_le (z : List Bool) : (TzL Tx z).length <= z.length := Nat.le_trans (hTx (fE z)) (Found.Pnp3341.len_fE z)

/-- the guard forces z to be non-empty. -/
theorem z_long (z : List Bool) (hg : pow2 (mzL nx z) = (TzL Tx z).length) : (tl z).length + 1 <= z.length := by
  cases z with
  | nil =>
    have h1 : 1 <= (TzL Tx []).length := hg ▸ Found.Pnp2442.pow2_pos (mzL nx [])
    exact absurd (Nat.le_trans h1 (tz_le Tx hTx [])) (Nat.not_succ_le_zero 0)
  | cons _ _ => exact Nat.le_refl _

theorem bK_g (z : List Bool) (hg : pow2 (mzL nx z) = (TzL Tx z).length) : KzL Lx z + 1 <= z.length :=
  Nat.le_trans (Nat.succ_le_succ (Found.Pnp3339.cut_le z _)) (z_long nx Tx hTx z hg)

theorem hbm_g (z : List Bool) (hg : pow2 (mzL nx z) = (TzL Tx z).length) :
    pow2 (mzL nx z) * (mzL nx z + mzL nx z + 2) <= pe (.mul .x (.add (.add .x .x) (.c 2))) z.length := by
  have hp : pow2 (mzL nx z) <= z.length := hg ▸ tz_le Tx hTx z
  have hm : mzL nx z <= z.length := Nat.le_trans (Nat.le_of_lt (Found.Pnp310.lt_pow2 (mzL nx z))) hp
  exact Nat.mul_le_mul hp (Nat.add_le_add_right (Nat.add_le_add hm hm) 2)

theorem hP_g (z : List Bool) : (TzL Tx z).length + 1 <= pe (.add .x (.c 1)) z.length :=
  Nat.succ_le_succ (tz_le Tx hTx z)
end

/-- the fixed polynomial bounding the seed length. -/
def BmL : PE :=
  .mul (.add (.add (.mul (.add .x (.c 3)) (.add (.mul .x (.c 42)) (.c 1))) (.c 1)) (.mul (.add .x (.c 3)) (.add (.mul .x (.c 42)) (.c 1))))
    (.mul (.add (.mul (.c 42) .x) (.c 2))
      (.mul (.add (.mul .x (.c 42)) (.c 3)) (.add (.add (.mul .x (.c 42)) (.c 3)) (.c 1))))

theorem mL_le (n L N : Nat) (hn : n <= N) (hL : L <= N) :
    pKK n L * ((42 * L + 2) * hlen ((pJ L + 3) * (pJ L + 3 + 1))) <= pe BmL N := by
  have hJ : pJ L <= pJ N := Nat.mul_le_mul_right 42 hL
  have hq : (n + 3) * (pJ L + 1) <= (N + 3) * (pJ N + 1) :=
    Nat.mul_le_mul (Nat.add_le_add_right hn 3) (Nat.add_le_add_right hJ 1)
  have hK : pKK n L <= pKK N N := Nat.add_le_add (Nat.add_le_add_right hq 1) hq
  have hW : 42 * L + 2 <= 42 * N + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 42 hL) 2
  have hP : hlen ((pJ L + 3) * (pJ L + 3 + 1)) <= (pJ N + 3) * (pJ N + 3 + 1) :=
    Nat.le_trans (hlen_le _) (Nat.mul_le_mul (Nat.add_le_add_right hJ 3) (Nat.add_le_add_right (Nat.add_le_add_right hJ 3) 1))
  exact Nat.mul_le_mul hK (Nat.mul_le_mul hW hP)

section
variable (nx Lx : List Bool -> Nat) (hn : forall x, nx x <= x.length) (hL : forall x, Lx x <= x.length)
include hn hL

/-- **the seed length is at most BmL (|x|).** -/
theorem hmx_g (x : List Bool) : mL nx Lx x <= pe BmL x.length :=
  (Found.Pnp3343.mL_eq nx Lx x).symm ▸ mL_le (nx x) (Lx x) x.length (hn x) (hL x)

theorem hm_g (w : List Bool) : mL nx Lx (Found.Pnp261.fET w) <= pe BmL w.length :=
  Nat.le_trans (hmx_g nx Lx hn hL _) (Found.Pnp3.pe_mono _ _ (Found.Pnp2186.len_fET w) BmL)
end

end Found.Pnp3345

#print axioms Found.Pnp3345.tl_le
#print axioms Found.Pnp3345.cut_lez
#print axioms Found.Pnp3345.hlen_le
#print axioms Found.Pnp3345.tz_le
#print axioms Found.Pnp3345.z_long
#print axioms Found.Pnp3345.bK_g
#print axioms Found.Pnp3345.hbm_g
#print axioms Found.Pnp3345.hP_g
#print axioms Found.Pnp3345.mL_le
#print axioms Found.Pnp3345.hmx_g
#print axioms Found.Pnp3345.hm_g
