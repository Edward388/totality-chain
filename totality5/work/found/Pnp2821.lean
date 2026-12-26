/-
  T330 piece 2821. found/Pnp2821 -- W53s attack (q), step q-4: the mixed freezing condition is one Z_6 condition.
  Scale each gate's coefficients by scl F = 6 / kOf F (3 for period 2, 2 for period 3, 1 for period 6). Then
  6 divides the scaled sum exactly when kOf F divides the sum (md2_of_three, md3_of_two, md_kOf_of_scl). So a single
  zero-sum condition in Z_6 on the scaled linear forms gives the mixed condition of zs_nsep_cls (Pnp2819), and the
  list does not separate AND (zs_nsep_scl). The scaled vectors of period-2 gates lie in {0,3} and those of period-3
  gates in {0,2,4}, so this is a zero-sum problem in a group of the form Z_2^a x Z_3^b x Z_6^c.
    * one_mul6, md2_per6, md6_three_per, md6_two_per, md2_of_three, md3_of_two, scl, md_kOf_of_scl, zs_nsep_scl.
  CIC dependence: none.
-/
import found.Pnp2820
namespace Found.Pnp2821
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2678 (Sep)

theorem one_mul6 : forall a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => by
    show 1 * a + 1 = a + 1
    rw [one_mul6 a]

theorem two_pos : 0 < 2 := Nat.succ_pos 1
theorem three_pos : 0 < 3 := Nat.succ_pos 2

theorem md2_per6 (v : Nat) : md 2 (v + 6) = md 2 v := by
  rw [LibMod.md_add (hn := two_pos) v 6]
  show md 2 (md 2 v + 0) = md 2 v
  rw [Nat.add_zero, LibMod.md_md two_pos v]

theorem md3_per6 (v : Nat) : md 3 (v + 6) = md 3 v := by
  rw [LibMod.md_add (hn := three_pos) v 6]
  show md 3 (md 3 v + 0) = md 3 v
  rw [Nat.add_zero, LibMod.md_md three_pos v]

theorem md6_mul_per (c v : Nat) : md 6 (c * (v + 6)) = md 6 (c * v) := by
  rw [← LibMod.md_mul_r Found.Pnp2678.six_pos c (v + 6), ← LibMod.md_mul_r Found.Pnp2678.six_pos c v, LibMod.md_add (hn := Found.Pnp2678.six_pos) v 6]
  show md 6 (c * md 6 (md 6 v + 0)) = md 6 (c * md 6 v)
  rw [Nat.add_zero, LibMod.md_md Found.Pnp2678.six_pos v]

theorem perN_mul (F : Nat -> Nat) (hp : forall v, F (v + 6) = F v) (r : Nat) : forall q, F (r + 6 * q) = F r
  | 0 => rfl
  | q + 1 => by
    show F (r + (6 * q + 6)) = F r
    rw [(Nat.add_assoc r (6 * q) 6).symm, hp, perN_mul F hp r q]

theorem perN_md (F : Nat -> Nat) (hp : forall v, F (v + 6) = F v) (v : Nat) : F v = F (md 6 v) := by
  have e : md 6 v + 6 * LibMod.dv 6 v = v := by rw [Nat.add_comm]; exact (LibMod.spec 6 v).symm
  rw [(congrArg F e).symm.trans (perN_mul F hp (md 6 v) (LibMod.dv 6 v))]

theorem md2_of_three (a : Nat) (h : md 6 (3 * a) = 0) : md 2 a = 0 := by
  rw [perN_md (fun v => md 2 v) md2_per6 a]
  rw [perN_md (fun v => md 6 (3 * v)) (md6_mul_per 3) a] at h
  have hl := LibMod.md_lt Found.Pnp2678.six_pos a
  revert h
  show md 6 (3 * md 6 a) = 0 -> md 2 (md 6 a) = 0
  generalize md 6 a = r at hl
  intro h
  obtain e0|e0|e0|e0|e0|e0 := Found.Pnp2659.lt6 r hl <;> subst e0 <;> first | rfl | exact nomatch h

theorem md3_of_two (a : Nat) (h : md 6 (2 * a) = 0) : md 3 a = 0 := by
  rw [perN_md (fun v => md 3 v) md3_per6 a]
  rw [perN_md (fun v => md 6 (2 * v)) (md6_mul_per 2) a] at h
  have hl := LibMod.md_lt Found.Pnp2678.six_pos a
  revert h
  show md 6 (2 * md 6 a) = 0 -> md 3 (md 6 a) = 0
  generalize md 6 a = r at hl
  intro h
  obtain e0|e0|e0|e0|e0|e0 := Found.Pnp2659.lt6 r hl <;> subst e0 <;> first | rfl | exact nomatch h

/-- The scale 6 / kOf F. -/
def scl (F : Nat -> Bool) : Nat := cond (Found.Pnp2817.chk2 F) 3 (cond (Found.Pnp2817.chk3 F) 2 1)

theorem md_kOf_of_scl (F : Nat -> Bool) (a : Nat) (h : md 6 (scl F * a) = 0) : md (Found.Pnp2819.kOf F) a = 0 := by
  unfold scl at h
  unfold Found.Pnp2819.kOf
  cases h2 : Found.Pnp2817.chk2 F with
  | true => rw [h2] at h; exact md2_of_three a h
  | false =>
    rw [h2] at h
    cases h3 : Found.Pnp2817.chk3 F with
    | true => rw [h3] at h; exact md3_of_two a h
    | false => rw [h3] at h; show md 6 a = 0; rw [← one_mul6 a]; exact h

/-- **One Z_6 zero-sum on the scaled forms breaks separation.** -/
theorem zs_nsep_scl (n : Nat) (S : Nat -> Bool) (i0 : Nat) (hi : i0 < n) (hs : S i0 = true) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hz : forall g, List.Mem g gs -> md 6 (lsum (fun i => scl g.2 * g.1 i) S n) = 0) : Not (Sep n gs) :=
  Found.Pnp2819.zs_nsep_cls n S i0 hi hs gs hp (fun g hg => md_kOf_of_scl g.2 _
    ((congrArg (md 6) (Found.Pnp2657.lsum_mul (scl g.2) g.1 S n)).symm.trans (hz g hg)))

end Found.Pnp2821

#print axioms Found.Pnp2821.one_mul6
#print axioms Found.Pnp2821.two_pos
#print axioms Found.Pnp2821.three_pos
#print axioms Found.Pnp2821.md2_per6
#print axioms Found.Pnp2821.md3_per6
#print axioms Found.Pnp2821.md6_mul_per
#print axioms Found.Pnp2821.perN_mul
#print axioms Found.Pnp2821.perN_md
#print axioms Found.Pnp2821.md2_of_three
#print axioms Found.Pnp2821.md3_of_two
#print axioms Found.Pnp2821.md_kOf_of_scl
#print axioms Found.Pnp2821.zs_nsep_scl
