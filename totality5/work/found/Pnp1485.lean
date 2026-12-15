/-
  T330 piece 1485. found/Pnp1485 -- the zero node checks of all slots (route (a)-2, PNP_MAP note 91
  progress 113): the record checks are unrolled over r < T with constant slot bits Ps r, and the zero
  node cells do not depend on the item, so the checker runs T zero node checks (Pnp1484.ZCellAt)
  one after the other once, before the item loop. ZAllAt q o e ... Ps T: the check of slot r sits at
  o r with its drain at e r and goes on to o (r + 1). zall_run: from o 0 the run either leaves to Nn or
  reaches o n with every slot r < n accepted, the work registers back in their state and every other
  register kept, within n (23 W + 8 Lp + 8) steps when every slot has at most Lp bits. zall_sound:
  reaching o T gives the zero node hypothesis of Pnp1483.ent_lck for every r < T.

  FrZ, ZAllAt; bnd_z, zall_run, zall_sound.
    * ZAllAt; zall_run, zall_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1484

namespace Found.Pnp1485

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp70 (bsel)
open Found.Pnp1289 (rdL rb)
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp1484 (ZCellAt zcell_run zcell_sound)

/-- Registers outside the work registers are kept. -/
def FrZ (G D S P : Nat) (x y : Nat -> List Bool) : Prop :=
  forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
    Nat.beq i S = false -> Nat.beq i P = false -> y i = x i

/-- The zero node checks of slots 0 .. T - 1, unrolled. -/
def ZAllAt (q : List IIns) (o e : Nat -> Nat) (k S G P D Nn : Nat) (Ps : Nat -> List Bool) (T : Nat) : Prop :=
  forall r, r < T -> ZCellAt q (o r) k S G P D (e r) (o (r + 1)) Nn (Ps r)

theorem bnd_z (W l Lp : Nat) (h : l <= Lp) :
    7 * 0 + 2 + l + (21 * W + 3 + 6 * (0 + l)) + (0 + l + W + 1) + (0 + 1) + (W + 1) <= 23 * W + 8 * Lp + 8 := by
  have e : 7 * 0 + 2 + l + (21 * W + 3 + 6 * (0 + l)) + (0 + l + W + 1) + (0 + 1) + (W + 1) = 23 * W + 8 * l + 8 := by
    lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 h) _) _

theorem zall_run (xs : List (List Bool)) (q : List IIns) (o e : Nat -> Nat) (k S G P D Nn : Nat) (Ps : Nat -> List Bool)
    (T : Nat) (hz : ZAllAt q o e k S G P D Nn Ps T)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) (hSD : Nat.beq S D = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false) (hPD : Nat.beq P D = false) (hPS : Nat.beq P S = false)
    (W Lp : Nat) (hLp : forall r, (Ps r).length <= Lp) (x : Nat -> List Bool)
    (h0 : x S = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = [])
    (h4 : x (G + 4) = []) (hp : x P = []) (hd : x D = []) :
    forall n, n <= T -> Exists fun N => Exists fun y => N <= n * (23 * W + 8 * Lp + 8) /\
      (IRuns xs q N (o 0) x Nn y \/
        (IRuns xs q N (o 0) x (o n) y /\ (forall r, r < n -> allF (rdL xs k (binV (rA (Ps r) [])) W []) = true) /\
          y S = onesL W /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\ y P = [] /\
          y D = [] /\ FrZ G D S P x y))
  | 0, _ => ⟨0, x, Nat.zero_le _, Or.inr ⟨⟨rfl, fun _ => rfl⟩, fun r hr => absurd hr (Nat.not_lt_zero r),
      h0, h1, h2, h3, h4, hp, hd, fun _ _ _ _ _ => rfl⟩⟩
  | n + 1, hn => by
    have em : (n + 1) * (23 * W + 8 * Lp + 8) = n * (23 * W + 8 * Lp + 8) + (23 * W + 8 * Lp + 8) := Nat.succ_mul _ _
    obtain ⟨N, y, bN, hor⟩ := zall_run xs q o e k S G P D Nn Ps T hz hD hSD hS hP hPD hPS W Lp hLp x h0 h1 h2 h3 h4 hp hd n
      (Nat.le_of_succ_le hn)
    cases hor with
    | inl R => exact ⟨N, y, Nat.le_trans bN (by rw [em]; exact Nat.le_add_right _ _), Or.inl R⟩
    | inr hh =>
      obtain ⟨R, ha, s1, g1, g2, g3, g4, p1, d1, f1⟩ := hh
      obtain ⟨N2, y2, b2, R2, z2, s2, k1, k2, k3, k4, p2, f2⟩ :=
        zcell_run xs q (o n) k S G P D (e n) (o (n + 1)) Nn (Ps n) (hz n hn) hD hSD hS hP hPD hPS W y s1 g1 g2 g3 g4 p1 d1
      have bb : N + N2 <= (n + 1) * (23 * W + 8 * Lp + 8) := by
        rw [em]; exact Nat.add_le_add bN (Nat.le_trans b2 (bnd_z W _ Lp (hLp n)))
      have RR := iruns_seq xs q N N2 (o 0) (o n) _ x y y2 R R2
      cases hb : allF (rdL xs k (binV (rA (Ps n) [])) W []) with
      | false =>
        rw [hb] at RR
        exact ⟨N + N2, y2, bb, Or.inl RR⟩
      | true =>
        rw [hb] at RR
        refine ⟨N + N2, y2, bb, Or.inr ⟨RR, fun r hr => ?_, s2, k1, k2, k3, k4, p2, z2 hb,
          fun i hg hiD hiS hiP => by rw [f2 i hg hiD hiS hiP]; exact f1 i hg hiD hiS hiP⟩⟩
        cases Nat.lt_or_ge r n with
        | inl lt => exact ha r lt
        | inr ge =>
          have rn : r = n := Nat.le_antisymm (Nat.le_of_lt_succ hr) ge
          rw [rn]; exact hb

/-- Reaching the end of the checks gives the zero node cells of every slot. -/
theorem zall_sound (xs : List (List Bool)) (k W T : Nat) (Ps : Nat -> List Bool)
    (h : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) W []) = true) :
    forall r, r < T -> forall i, i < W -> rb xs k (binV (rA (Ps r) []) + i) = false :=
  fun r hr => zcell_sound xs k W (Ps r) (h r hr)

end Found.Pnp1485

#print axioms Found.Pnp1485.bnd_z
#print axioms Found.Pnp1485.zall_run
#print axioms Found.Pnp1485.zall_sound
