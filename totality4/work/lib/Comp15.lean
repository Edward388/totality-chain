/-
  lib/Comp15.lean — T46 shared library (G1557b, discriminant −15, class number 2): genus characters of
  f₁ = x² + xy + 4y² and f₂ = 2x² + xy + 2y² (LibSplit15).

    chk1_true, chk2_true    tables mod 15: f₁ ≡ 1, 4 and f₂ ≡ 2, 8 (mod 15) on values prime to 15
    gen1, gen2              f(x, y) = p, 3 ∤ p, 5 ∤ p ⇒ md 15 p in the list
    not_both                no p prime to 15 is represented by both
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split15
import lib.Comp40

namespace LibComp15
open LibMod LibGcd LibChi11 LibSplit15

def inL2 (r A B : Nat) : Bool := Nat.beq r A || Nat.beq r B

def chk1 : Bool := allB 15 (fun a => allB 15 (fun b =>
  let r := md 15 (a * a + a * b + 4 * (b * b))
  (Nat.beq (md 3 r) 0 || Nat.beq (md 5 r) 0) || inL2 r 1 4))
def chk2 : Bool := allB 15 (fun a => allB 15 (fun b =>
  let r := md 15 (2 * (a * a) + a * b + 2 * (b * b))
  (Nat.beq (md 3 r) 0 || Nat.beq (md 5 r) 0) || inL2 r 2 8))

set_option maxRecDepth 100000 in
theorem chk1_true : chk1 = true := by decide
set_option maxRecDepth 100000 in
theorem chk2_true : chk2 = true := by decide

theorem res15 (x : Int) : ∃ r : Nat, ∃ A : Int, r < 15 ∧ x = (r : Int) + 15 * A := by
  obtain ⟨xn, c, hc⟩ := res_nat (P := 15) (by decide) x
  have s := spec 15 xn
  have hr := md_lt (n := 15) (by decide) xn
  refine ⟨md 15 xn, (dv 15 xn : Int) - c, hr, ?_⟩
  have e : (xn : Int) = 15 * (dv 15 xn : Int) + (md 15 xn : Int) := congrArg (fun n : Nat => (n : Int)) s
  have hc' : (xn : Int) - x = 15 * c := hc
  have hx : x = (xn : Int) - 15 * c := by rw [← hc']; lib_int
  rw [hx, e]; lib_int

theorem md3_of_md15 (p : Nat) : md 3 p = md 3 (md 15 p) := by
  have s := spec 15 p
  have e : p = md 15 p + 3 * (5 * dv 15 p) := by
    have : md 15 p + 3 * (5 * dv 15 p) = 15 * dv 15 p + md 15 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem md5_of_md15 (p : Nat) : md 5 p = md 5 (md 15 p) := by
  have s := spec 15 p
  have e : p = md 15 p + 5 * (3 * dv 15 p) := by
    have : md 15 p + 5 * (3 * dv 15 p) = 15 * dv 15 p + md 15 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem inL2_spec {r A B : Nat} (h : inL2 r A B = true) : r = A ∨ r = B := by
  unfold inL2 at h
  rcases LibGenus20.or2' h with h | h
  · exact Or.inl (Nat.eq_of_beq_eq_true h)
  · exact Or.inr (Nat.eq_of_beq_eq_true h)

theorem conclude {p r : Nat} (hr : md 15 p = r) (h3 : ¬ 3 ∣ p) (h5 : ¬ 5 ∣ p) {A B : Nat}
    (t : ((Nat.beq (md 3 r) 0 || Nat.beq (md 5 r) 0) || inL2 r A B) = true) :
    inL2 (md 15 p) A B = true := by
  rcases LibGenus20.or2' t with h | h
  · rcases LibGenus20.or2' h with h' | h'
    · exact absurd (dvd_of_md_zero (by rw [md3_of_md15, hr]; exact Nat.eq_of_beq_eq_true h')) h3
    · exact absurd (dvd_of_md_zero (by rw [md5_of_md15, hr]; exact Nat.eq_of_beq_eq_true h')) h5
  · rw [hr]; exact h

theorem sh1 (r s T A B : Int) : f1 (r + T * A) (s + T * B) - (r * r + r * s + 4 * (s * s))
    = T * (2 * (r * A) + T * (A * A) + r * B + s * A + T * (A * B) + 4 * (2 * (s * B) + T * (B * B))) := by
  unfold f1; lib_int
theorem sh2 (r s T A B : Int) : f2 (r + T * A) (s + T * B) - (2 * (r * r) + r * s + 2 * (s * s))
    = T * (2 * (2 * (r * A) + T * (A * A)) + r * B + s * A + T * (A * B) + 2 * (2 * (s * B) + T * (B * B))) := by
  unfold f2; lib_int

theorem c4 : ((4 : Nat) : Int) = 4 := rfl
theorem c15 : ((15 : Nat) : Int) = 15 := rfl

theorem gen1 {x y : Int} {p : Nat} (h : f1 x y = (p : Int)) (h3 : ¬ 3 ∣ p) (h5 : ¬ 5 ∣ p) :
    inL2 (md 15 p) 1 4 = true := by
  obtain ⟨r, A, hr, hx⟩ := res15 x
  obtain ⟨s, B, hs, hy⟩ := res15 y
  have hd : IDv ((15 : Nat) : Int) ((p : Int) - ((r * r + r * s + 4 * (s * s) : Nat) : Int)) := by
    refine ⟨2 * ((r : Int) * A) + 15 * (A * A) + (r : Int) * B + (s : Int) * A + 15 * (A * B)
      + 4 * (2 * ((s : Int) * B) + 15 * (B * B)), ?_⟩
    rw [← h, hx, hy, LibTwoSqJacobi.cast_add, LibTwoSqJacobi.cast_add, LibGenus20.cast_mul', LibGenus20.cast_mul',
      LibGenus20.cast_mul', LibGenus20.cast_mul', c4, c15]
    exact sh1 _ _ 15 A B
  have e := LibChi11.md_eq_of_idv (by decide) hd
  have t : ((Nat.beq (md 3 (md 15 (r * r + r * s + 4 * (s * s)))) 0 || Nat.beq (md 5 (md 15 (r * r + r * s + 4 * (s * s)))) 0)
      || inL2 (md 15 (r * r + r * s + 4 * (s * s))) 1 4) = true :=
    allB_spec _ _ (allB_spec _ _ chk1_true r hr) s hs
  exact conclude e h3 h5 t

theorem gen2 {x y : Int} {p : Nat} (h : f2 x y = (p : Int)) (h3 : ¬ 3 ∣ p) (h5 : ¬ 5 ∣ p) :
    inL2 (md 15 p) 2 8 = true := by
  obtain ⟨r, A, hr, hx⟩ := res15 x
  obtain ⟨s, B, hs, hy⟩ := res15 y
  have hd : IDv ((15 : Nat) : Int) ((p : Int) - ((2 * (r * r) + r * s + 2 * (s * s) : Nat) : Int)) := by
    refine ⟨2 * (2 * ((r : Int) * A) + 15 * (A * A)) + (r : Int) * B + (s : Int) * A + 15 * (A * B)
      + 2 * (2 * ((s : Int) * B) + 15 * (B * B)), ?_⟩
    rw [← h, hx, hy, LibTwoSqJacobi.cast_add, LibTwoSqJacobi.cast_add, LibGenus20.cast_mul', LibGenus20.cast_mul',
      LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.c2, c15]
    exact sh2 _ _ 15 A B
  have e := LibChi11.md_eq_of_idv (by decide) hd
  have t : ((Nat.beq (md 3 (md 15 (2 * (r * r) + r * s + 2 * (s * s)))) 0 || Nat.beq (md 5 (md 15 (2 * (r * r) + r * s + 2 * (s * s)))) 0)
      || inL2 (md 15 (2 * (r * r) + r * s + 2 * (s * s))) 2 8) = true :=
    allB_spec _ _ (allB_spec _ _ chk2_true r hr) s hs
  exact conclude e h3 h5 t

theorem not_both {p : Nat} {x y u v : Int} (h1 : f1 x y = (p : Int)) (h2' : f2 u v = (p : Int)) (h3 : ¬ 3 ∣ p) (h5 : ¬ 5 ∣ p) : False := by
  rcases inL2_spec (gen1 h1 h3 h5) with a | a <;> rcases inL2_spec (gen2 h2' h3 h5) with b | b <;>
    (rw [a] at b; exact absurd b (by decide))

end LibComp15

#print axioms LibComp15.chk1_true
#print axioms LibComp15.chk2_true
#print axioms LibComp15.gen1
#print axioms LibComp15.gen2
#print axioms LibComp15.not_both

#print axioms LibComp15.res15
#print axioms LibComp15.md3_of_md15
#print axioms LibComp15.md5_of_md15
#print axioms LibComp15.inL2_spec
#print axioms LibComp15.conclude
#print axioms LibComp15.sh1
#print axioms LibComp15.sh2
#print axioms LibComp15.c4
#print axioms LibComp15.c15
