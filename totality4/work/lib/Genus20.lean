/-
  lib/Genus20.lean — T46 shared library (G1547b, discriminant −20): the genus characters of the two forms.

    res20      every integer is r + 20A with r < 20
    gen1       f₁(x, y) = p, 2 ∤ p, 5 ∤ p ⇒ p ≡ 1 or 9 (mod 20)
    gen2       f₂(x, y) = p, 2 ∤ p, 5 ∤ p ⇒ p ≡ 3 or 7 (mod 20)
    not_both   no p prime to 10 is represented by both f₁ and f₂
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Comp20

namespace LibGenus20
open LibMod LibGcd LibChi11 LibComp20

theorem res20 (x : Int) : ∃ r : Nat, ∃ A : Int, r < 20 ∧ x = (r : Int) + 20 * A := by
  obtain ⟨xn, c, hc⟩ := res_nat (P := 20) (by decide) x
  have s := spec 20 xn
  have hr := md_lt (n := 20) (by decide) xn
  refine ⟨md 20 xn, (dv 20 xn : Int) - c, hr, ?_⟩
  have e : (xn : Int) = 20 * (dv 20 xn : Int) + (md 20 xn : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) s
    exact this
  have hc' : (xn : Int) - x = 20 * c := hc
  have hx : x = (xn : Int) - 20 * c := by rw [← hc']; lib_int
  rw [hx, e]; lib_int

theorem md2_of_md20 (p : Nat) : md 2 p = md 2 (md 20 p) := by
  have s := spec 20 p
  have e : p = md 20 p + 2 * (10 * dv 20 p) := by
    have : md 20 p + 2 * (10 * dv 20 p) = 20 * dv 20 p + md 20 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem md5_of_md20 (p : Nat) : md 5 p = md 5 (md 20 p) := by
  have s := spec 20 p
  have e : p = md 20 p + 5 * (4 * dv 20 p) := by
    have : md 20 p + 5 * (4 * dv 20 p) = 20 * dv 20 p + md 20 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem cast_mul' (x y : Nat) : ((x * y : Nat) : Int) = (x : Int) * (y : Int) := rfl
theorem c5 : ((5 : Nat) : Int) = 5 := rfl
theorem c2 : ((2 : Nat) : Int) = 2 := rfl
theorem c3 : ((3 : Nat) : Int) = 3 := rfl
theorem c20 : ((20 : Nat) : Int) = 20 := rfl

theorem or3' {a b c : Bool} (h : (a || b || c) = true) : a = true ∨ b = true ∨ c = true := LibTheta11.or3 h

theorem or2' {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Bool.noConfusion h

theorem conclude {p r : Nat} (hr : md 20 p = r) (h2 : ¬ 2 ∣ p) (h5 : ¬ 5 ∣ p) {A B : Nat}
    (t : ((Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0) || Nat.beq r A || Nat.beq r B) = true) :
    md 20 p = A ∨ md 20 p = B := by
  rcases or3' t with h | h | h
  · rcases or2' h with h' | h'
    · exact absurd (dvd_of_md_zero (by rw [md2_of_md20, hr]; exact Nat.eq_of_beq_eq_true h')) h2
    · exact absurd (dvd_of_md_zero (by rw [md5_of_md20, hr]; exact Nat.eq_of_beq_eq_true h')) h5
  · exact Or.inl (hr.trans (Nat.eq_of_beq_eq_true h))
  · exact Or.inr (hr.trans (Nat.eq_of_beq_eq_true h))

theorem sh1 (r s T A B : Int) : f1 (r + T * A) (s + T * B) - (r * r + 5 * (s * s))
    = T * (2 * (r * A) + T * (A * A) + 5 * (2 * (s * B) + T * (B * B))) := by unfold f1; lib_int

theorem sh2 (r s T A B : Int) : f2 (r + T * A) (s + T * B) - (2 * (r * r) + 2 * (r * s) + 3 * (s * s))
    = T * (4 * (r * A) + 2 * T * (A * A) + 2 * (r * B) + 2 * (s * A) + 2 * T * (A * B) + 6 * (s * B) + 3 * T * (B * B)) := by
  unfold f2; lib_int

theorem gen1 {x y : Int} {p : Nat} (h : f1 x y = (p : Int)) (h2 : ¬ 2 ∣ p) (h5 : ¬ 5 ∣ p) :
    md 20 p = 1 ∨ md 20 p = 9 := by
  obtain ⟨r, A, hr, hx⟩ := res20 x
  obtain ⟨s, B, hs, hy⟩ := res20 y
  have hd : IDv ((20 : Nat) : Int) ((p : Int) - ((r * r + 5 * (s * s) : Nat) : Int)) := by
    refine ⟨2 * ((r : Int) * A) + 20 * (A * A) + 5 * (2 * ((s : Int) * B) + 20 * (B * B)), ?_⟩
    rw [← h, hx, hy, LibTwoSqJacobi.cast_add, cast_mul', cast_mul', cast_mul', c5, c20]
    exact sh1 _ _ 20 A B
  have e := LibChi11.md_eq_of_idv (by decide) hd
  have t : ((Nat.beq (md 2 (md 20 (r * r + 5 * (s * s)))) 0 || Nat.beq (md 5 (md 20 (r * r + 5 * (s * s)))) 0)
      || Nat.beq (md 20 (r * r + 5 * (s * s))) 1 || Nat.beq (md 20 (r * r + 5 * (s * s))) 9) = true :=
    allB_spec _ _ (allB_spec _ _ LibComp20.chk1_true r hr) s hs
  exact conclude (A := 1) (B := 9) e h2 h5 t

theorem gen2 {x y : Int} {p : Nat} (h : f2 x y = (p : Int)) (h2 : ¬ 2 ∣ p) (h5 : ¬ 5 ∣ p) :
    md 20 p = 3 ∨ md 20 p = 7 := by
  obtain ⟨r, A, hr, hx⟩ := res20 x
  obtain ⟨s, B, hs, hy⟩ := res20 y
  have hd : IDv ((20 : Nat) : Int) ((p : Int) - ((2 * (r * r) + 2 * (r * s) + 3 * (s * s) : Nat) : Int)) := by
    refine ⟨4 * ((r : Int) * A) + 2 * 20 * (A * A) + 2 * ((r : Int) * B) + 2 * ((s : Int) * A) + 2 * 20 * (A * B) + 6 * ((s : Int) * B) + 3 * 20 * (B * B), ?_⟩
    rw [← h, hx, hy, LibTwoSqJacobi.cast_add, LibTwoSqJacobi.cast_add, cast_mul', cast_mul', cast_mul', cast_mul', cast_mul', cast_mul', c2, c3, c20]
    exact sh2 _ _ 20 A B
  have e := LibChi11.md_eq_of_idv (by decide) hd
  have t := allB_spec _ _ (allB_spec _ _ LibComp20.chk2_true r hr) s hs
  exact conclude e h2 h5 t

theorem not_both {p : Nat} {x y u v : Int} (h1 : f1 x y = (p : Int)) (h2' : f2 u v = (p : Int)) (h2 : ¬ 2 ∣ p) (h5 : ¬ 5 ∣ p) : False := by
  rcases gen1 h1 h2 h5 with a | a <;> rcases gen2 h2' h2 h5 with b | b <;> (rw [a] at b; exact absurd b (by decide))

end LibGenus20

#print axioms LibGenus20.res20
#print axioms LibGenus20.gen1
#print axioms LibGenus20.gen2
#print axioms LibGenus20.not_both

#print axioms LibGenus20.md2_of_md20
#print axioms LibGenus20.md5_of_md20
#print axioms LibGenus20.cast_mul'
#print axioms LibGenus20.c5
#print axioms LibGenus20.c2
#print axioms LibGenus20.c3
#print axioms LibGenus20.c20
#print axioms LibGenus20.or3'
#print axioms LibGenus20.or2'
#print axioms LibGenus20.conclude
#print axioms LibGenus20.sh1
#print axioms LibGenus20.sh2
