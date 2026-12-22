/-
  lib/acc/AccCDHalf.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 211 (moduli 4·m for the
  Tardos–Barrington bound): halving lowers the modulus of cube degree. If f is even on all subsets of U and has cube
  degree e modulo 4, then Y ↦ f(Y)/2 has cube degree e modulo 2 (CD_half). With h(x) = (x^2 + 3x)/2 ≡ C(x, 2)
  (mod 2): x ≡ 0 (mod 4) iff x and h(x) are even (z4_of, of_z4), and for P of cube degree d modulo 4 the function
  h ∘ P has cube degree 2d modulo 2 (CD_h2). So "P ≡ 0 mod 4" becomes two parity conditions of degree ≤ 2d.
    dv4, m24, dv_add, sq3_even, CD_up, CD_half, z4_of, of_z4, CD_h2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCWSys

namespace LibAccCDHalf
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg

/-- md 2 (x / 2) depends only on x mod 4. -/
theorem dv4 (a : Nat) : md 2 (dv 2 a) = md 2 (dv 2 (md 4 a)) := by
  have h2 : 0 < 2 := by decide
  have e : a = 2 * (2 * dv 4 a + dv 2 (md 4 a)) + md 2 (md 4 a) := by
    have s1 := spec 4 a
    have s2 := spec 2 (md 4 a)
    generalize dv 2 (md 4 a) = r1 at s2 ⊢
    generalize md 2 (md 4 a) = r0 at s2 ⊢
    generalize md 4 a = r at s1 s2 ⊢
    generalize dv 4 a = q at s1 ⊢
    rw [s1, s2]; lib_nat
  have u := (md_unique (md_lt h2 (md 4 a)) e).2
  rw [u, Nat.add_comm, md_add_mul h2]

theorem m24 (a : Nat) : md 2 a = md 2 (md 4 a) := by
  have e : 4 * dv 4 a + md 4 a = md 4 a + 2 * (2 * dv 4 a) := by
    generalize dv 4 a = q; generalize md 4 a = r; lib_nat
  exact (congrArg (md 2) ((spec 4 a).trans e)).trans (md_add_mul (by decide : 0 < 2) _ _)

theorem dv_add (a b : Nat) (ha : md 2 a = 0) : dv 2 (a + b) = dv 2 a + dv 2 b := by
  have sa := spec 2 a
  have sb := spec 2 b
  rw [ha] at sa
  have e : a + b = 2 * (dv 2 a + dv 2 b) + md 2 b := by
    generalize dv 2 a = p at sa ⊢
    generalize dv 2 b = q at sb ⊢
    generalize md 2 b = t at sb ⊢
    rw [sa, sb]; lib_nat
  exact (md_unique (md_lt (by decide : 0 < 2) b) e).2

theorem sq3_even (x : Nat) : md 2 (x * x + 3 * x) = 0 :=
  match LibAccZeroSum.duoN x with
  | ⟨t, Or.inl e⟩ => (md_unique (by decide : 0 < 2) (show x * x + 3 * x = 2 * (t * t + t * t + 3 * t) + 0 by
      rw [e]; generalize t = u; lib_nat)).1
  | ⟨t, Or.inr e⟩ => (md_unique (by decide : 0 < 2) (show x * x + 3 * x = 2 * (t * t + t * t + 5 * t + 2) + 0 by
      rw [e]; generalize t = u; lib_nat)).1

theorem CD_up {m : Nat} (hm : 0 < m) (U : List Nat) (d : Nat) (f : List Nat → Nat) (h : CD m U d f) :
    ∀ k, CD m U (d + k) f
  | 0 => h
  | k + 1 => CD_mono hm U (d + k) f (CD_up hm U d f h k)

/-- **Halving: cube degree modulo 4 of an even function gives cube degree modulo 2 of its half.** -/
theorem CD_half : ∀ (U : List Nat) (e : Nat) (f : List Nat → Nat), (∀ Y, Y ∈ pw U → md 2 (f Y) = 0) →
    CD 4 U e f → CD 2 U e (fun Y => dv 2 (f Y))
  | [], _, _, _, _ => trivial
  | x :: U, 0, f, hev, ⟨h1, h2⟩ =>
    ⟨CD_half U 0 f (fun Y hY => hev Y (pw_l hY)) h1, fun Y hY => by
      show md 2 (dv 2 (f (x :: Y))) = md 2 (dv 2 (f Y))
      rw [dv4 (f (x :: Y)), h2 Y hY, ← dv4]⟩
  | x :: U, d + 1, f, hev, ⟨h1, g, hg, h2⟩ => by
    have h2p : 0 < 2 := by decide
    have hgev : ∀ Y, Y ∈ pw U → md 2 (g Y) = 0 := by
      intro Y hY
      have a1 : md 2 (f Y + g Y) = 0 := by
        rw [m24, ← h2 Y hY, ← m24]; exact hev _ (pw_r hY)
      rw [md_add h2p, hev Y (pw_l hY), Nat.zero_add, md_md h2p] at a1
      exact a1
    refine ⟨CD_half U (d + 1) f (fun Y hY => hev Y (pw_l hY)) h1, fun Y => dv 2 (g Y), CD_half U d g hgev hg, ?_⟩
    intro Y hY
    show md 2 (dv 2 (f (x :: Y))) = md 2 (dv 2 (f Y) + dv 2 (g Y))
    rw [dv4 (f (x :: Y)), h2 Y hY, ← dv4, dv_add _ _ (hev Y (pw_l hY))]

theorem z4_of (x : Nat) (hx : md 2 x = 0) (hh : md 2 (dv 2 (x * x + 3 * x)) = 0) : md 4 x = 0 := by
  have sx := spec 2 x
  rw [hx] at sx
  generalize dv 2 x = y at sx
  subst sx
  have e : (2 * y + 0) * (2 * y + 0) + 3 * (2 * y + 0) = 2 * (y + 2 * (y * y + y)) + 0 := by lib_nat
  rw [e, (md_unique (by decide : 0 < 2) rfl).2, md_add_mul (by decide : 0 < 2)] at hh
  have sy := spec 2 y
  rw [hh] at sy
  generalize dv 2 y = z at sy
  subst sy
  exact (md_unique (by decide : 0 < 4) (show 2 * (2 * z + 0) + 0 = 4 * z + 0 by lib_nat)).1

theorem of_z4 (x : Nat) (h : md 4 x = 0) : md 2 x = 0 ∧ md 2 (dv 2 (x * x + 3 * x)) = 0 := by
  have sx := spec 4 x
  rw [h] at sx
  generalize dv 4 x = z at sx
  subst sx
  refine ⟨(md_unique (by decide : 0 < 2) (show 4 * z + 0 = 2 * (2 * z) + 0 by lib_nat)).1, ?_⟩
  have e : (4 * z + 0) * (4 * z + 0) + 3 * (4 * z + 0) = 2 * (2 * (4 * z * z + 3 * z)) + 0 := by lib_nat
  rw [e, (md_unique (by decide : 0 < 2) rfl).2]
  exact (md_unique (by decide : 0 < 2) (show 2 * (4 * z * z + 3 * z) = 2 * (4 * z * z + 3 * z) + 0 from rfl)).1

/-- **The second parity condition of "≡ 0 mod 4" has cube degree 2d modulo 2.** -/
theorem CD_h2 (U : List Nat) (d : Nat) (P : List Nat → Nat) (hP : CD 4 U d P) :
    CD 2 U (d + d) (fun Y => dv 2 (P Y * P Y + 3 * P Y)) := by
  have h4 : 0 < 4 := by decide
  have t : CD 4 U (d + d) (fun Y => P Y * P Y + 3 * P Y) :=
    CD_add h4 U (d + d) _ _ (CD_mul h4 U d d P P hP hP) (CD_smul h4 3 U (d + d) P (CD_up h4 U d P hP d))
  exact CD_half U (d + d) _ (fun Y _ => sq3_even (P Y)) t

end LibAccCDHalf

#print axioms LibAccCDHalf.dv4
#print axioms LibAccCDHalf.m24
#print axioms LibAccCDHalf.dv_add
#print axioms LibAccCDHalf.sq3_even
#print axioms LibAccCDHalf.CD_up
#print axioms LibAccCDHalf.CD_half
#print axioms LibAccCDHalf.z4_of
#print axioms LibAccCDHalf.of_z4
#print axioms LibAccCDHalf.CD_h2
