/-
  T330 piece 2894. found/Pnp2894 -- cell 3, step C2b-3f-4: the register machine computes the zeta transform.
  OkB w j B0 follows from B0 * pw2 j < 2^(w+1) (ok_of): the values stay below B0 * 2^j. zeta_rm: if a table of
  pw2 k one-word blocks, with values at most B0 and B0 * pw2 k < 2^(w+1), reads as the leaves of a full tree t of
  depth k (mapT bl = map fz (subsD k t)), then loopP with a counter of length k ends with one block on register 9
  whose values are flat (zeta t), the zeta transform of lib/acc AccZetaTree (via Pnp2875.zeta_passes).
    * add_mul', pw2_pos, ok_of, mapL_eq, zeta_rm.
  CIC dependence: none.
-/
import found.Pnp2893
namespace Found.Pnp2894
set_option autoImplicit false
open LibAccZetaTree (BT Full zeta)
open Found.Pnp2874 (flat)
open Found.Pnp2875 (fz subsD mapL rounds zeta_passes)
open Found.Pnp2879 (RunsI)
open Found.Pnp2889 (tbl)
open Found.Pnp2891 (mapT)
open Found.Pnp2892 (TblN LeT)
open Found.Pnp2893 (loopP pw2 OkB iterP loopN loop_run iter_rounds)

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

theorem pw2_pos : forall j : Nat, 1 <= pw2 j
  | 0 => Nat.le_refl 1
  | j + 1 => Nat.le_trans (pw2_pos j) (Nat.le_add_right (pw2 j) (pw2 j))

theorem ok_of (w : Nat) : forall (j B0 : Nat), B0 * pw2 j < 2 ^ (w + 1) -> OkB w j B0
  | 0, _, _ => True.intro
  | j + 1, B0, h => by
    have e : B0 * pw2 (j + 1) = B0 * pw2 j + B0 * pw2 j := Nat.left_distrib B0 (pw2 j) (pw2 j)
    rw [e] at h
    have h1 : B0 <= B0 * pw2 j := by
      have := Nat.mul_le_mul_left B0 (pw2_pos j)
      rw [Nat.mul_one] at this
      exact this
    refine And.intro (Nat.lt_of_le_of_lt (Nat.add_le_add h1 h1) h) (ok_of w j (B0 + B0) ?_)
    rw [add_mul']
    exact h

theorem mapL_eq (f : BT -> List Nat) : forall (ts : List BT), mapL f ts = ts.map f
  | [] => rfl
  | t :: ts => congrArg (List.cons (f t)) (mapL_eq f ts)

/-- **The register machine computes the zeta transform.** -/
theorem zeta_rm (w k B0 : Nat) (t : BT) (ht : Full k t) (bl : List (List (List Bool))) (c : List Bool)
    (x : Nat -> List Bool) (hc : c.length = k) (hb : TblN w (0 + 1) (pw2 k) bl) (hl : LeT B0 bl)
    (hB : B0 * pw2 k < 2 ^ (w + 1)) (hv : mapT bl = mapL fz (subsD k t))
    (h11 : x 11 = c) (h9 : x 9 = tbl bl []) (h10 : x 10 = [])
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) :
    Exists fun y : Nat -> List Bool => Exists fun bl' : List (List (List Bool)) =>
      RunsI loopP (loopN k bl) 0 x 187 y /\ y 9 = tbl bl' [] /\ mapT bl' = [flat (zeta t)] /\
      (forall i, 11 < i -> y i = x i) := by
  have hok := ok_of w k B0 hB
  have ⟨y, r, y9, _, yo⟩ := loop_run w k 0 B0 bl c x hc hb hl hok h11 h9 h10 h0 h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨y, iterP k bl, r, y9, ?_, yo⟩
  rw [iter_rounds w k 0 B0 bl hb hl hok, hv]
  exact zeta_passes k t ht

end Found.Pnp2894

#print axioms Found.Pnp2894.add_mul'
#print axioms Found.Pnp2894.pw2_pos
#print axioms Found.Pnp2894.ok_of
#print axioms Found.Pnp2894.mapL_eq
#print axioms Found.Pnp2894.zeta_rm
