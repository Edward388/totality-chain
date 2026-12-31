/-
  lib/Comp40.lean — T46 shared library (G1559c, discriminant −40, class number 2): genus characters of the forms
  g₁ = x² + 10y² = gd1 5 and g₂ = 2x² + 5y² = gd2 5 (LibPairDiag).

    chk1_true, chk2_true    tables mod 40: g₁ ≡ 1, 9, 11, 19 and g₂ ≡ 7, 13, 23, 37 (mod 40) on values prime to 10
    gen1, gen2              g(x, y) = p, 2 ∤ p, 5 ∤ p ⇒ md 40 p in the list
    not_both                no p prime to 10 is represented by both
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairDiag
import lib.Genus20

namespace LibComp40
open LibMod LibGcd LibChi11 LibPairDiag

def inL (r A B C D : Nat) : Bool := Nat.beq r A || Nat.beq r B || Nat.beq r C || Nat.beq r D

def chk1 : Bool := allB 40 (fun a => allB 40 (fun b =>
  let r := md 40 (a * a + 10 * (b * b))
  (Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0) || inL r 1 9 11 19))
def chk2 : Bool := allB 40 (fun a => allB 40 (fun b =>
  let r := md 40 (2 * (a * a) + 5 * (b * b))
  (Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0) || inL r 7 13 23 37))

set_option maxRecDepth 100000 in
theorem chk1_true : chk1 = true := by decide
set_option maxRecDepth 100000 in
theorem chk2_true : chk2 = true := by decide

theorem res40 (x : Int) : ∃ r : Nat, ∃ A : Int, r < 40 ∧ x = (r : Int) + 40 * A := by
  obtain ⟨xn, c, hc⟩ := res_nat (P := 40) (by decide) x
  have s := spec 40 xn
  have hr := md_lt (n := 40) (by decide) xn
  refine ⟨md 40 xn, (dv 40 xn : Int) - c, hr, ?_⟩
  have e : (xn : Int) = 40 * (dv 40 xn : Int) + (md 40 xn : Int) := congrArg (fun n : Nat => (n : Int)) s
  have hc' : (xn : Int) - x = 40 * c := hc
  have hx : x = (xn : Int) - 40 * c := by rw [← hc']; lib_int
  rw [hx, e]; lib_int

theorem md2_of_md40 (p : Nat) : md 2 p = md 2 (md 40 p) := by
  have s := spec 40 p
  have e : p = md 40 p + 2 * (20 * dv 40 p) := by
    have : md 40 p + 2 * (20 * dv 40 p) = 40 * dv 40 p + md 40 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem md5_of_md40 (p : Nat) : md 5 p = md 5 (md 40 p) := by
  have s := spec 40 p
  have e : p = md 40 p + 5 * (8 * dv 40 p) := by
    have : md 40 p + 5 * (8 * dv 40 p) = 40 * dv 40 p + md 40 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem inL_spec {r A B C D : Nat} (h : inL r A B C D = true) : r = A ∨ r = B ∨ r = C ∨ r = D := by
  unfold inL at h
  rcases LibGenus20.or2' h with h | h
  · rcases LibGenus20.or2' h with h | h
    · rcases LibGenus20.or2' h with h | h
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
    · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h)))
  · exact Or.inr (Or.inr (Or.inr (Nat.eq_of_beq_eq_true h)))

theorem conclude {p r : Nat} (hr : md 40 p = r) (h2 : ¬ 2 ∣ p) (h5 : ¬ 5 ∣ p) {A B C D : Nat}
    (t : ((Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0) || inL r A B C D) = true) :
    inL (md 40 p) A B C D = true := by
  rcases LibGenus20.or2' t with h | h
  · rcases LibGenus20.or2' h with h' | h'
    · exact absurd (dvd_of_md_zero (by rw [md2_of_md40, hr]; exact Nat.eq_of_beq_eq_true h')) h2
    · exact absurd (dvd_of_md_zero (by rw [md5_of_md40, hr]; exact Nat.eq_of_beq_eq_true h')) h5
  · rw [hr]; exact h

theorem sh1 (r s T A B : Int) : gd1 5 (r + T * A) (s + T * B) - (r * r + 10 * (s * s))
    = T * (2 * (r * A) + T * (A * A) + 10 * (2 * (s * B) + T * (B * B))) := by unfold gd1; lib_int
theorem sh2 (r s T A B : Int) : gd2 5 (r + T * A) (s + T * B) - (2 * (r * r) + 5 * (s * s))
    = T * (2 * (2 * (r * A) + T * (A * A)) + 5 * (2 * (s * B) + T * (B * B))) := by unfold gd2; lib_int

theorem c10 : ((10 : Nat) : Int) = 10 := rfl
theorem c40 : ((40 : Nat) : Int) = 40 := rfl

theorem gen1 {x y : Int} {p : Nat} (h : gd1 5 x y = (p : Int)) (h2 : ¬ 2 ∣ p) (h5 : ¬ 5 ∣ p) :
    inL (md 40 p) 1 9 11 19 = true := by
  obtain ⟨r, A, hr, hx⟩ := res40 x
  obtain ⟨s, B, hs, hy⟩ := res40 y
  have hd : IDv ((40 : Nat) : Int) ((p : Int) - ((r * r + 10 * (s * s) : Nat) : Int)) := by
    refine ⟨2 * ((r : Int) * A) + 40 * (A * A) + 10 * (2 * ((s : Int) * B) + 40 * (B * B)), ?_⟩
    rw [← h, hx, hy, LibTwoSqJacobi.cast_add, LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul', c10, c40]
    exact sh1 _ _ 40 A B
  have e := LibChi11.md_eq_of_idv (by decide) hd
  have t : ((Nat.beq (md 2 (md 40 (r * r + 10 * (s * s)))) 0 || Nat.beq (md 5 (md 40 (r * r + 10 * (s * s)))) 0)
      || inL (md 40 (r * r + 10 * (s * s))) 1 9 11 19) = true :=
    allB_spec _ _ (allB_spec _ _ chk1_true r hr) s hs
  exact conclude e h2 h5 t

theorem gen2 {x y : Int} {p : Nat} (h : gd2 5 x y = (p : Int)) (h2 : ¬ 2 ∣ p) (h5 : ¬ 5 ∣ p) :
    inL (md 40 p) 7 13 23 37 = true := by
  obtain ⟨r, A, hr, hx⟩ := res40 x
  obtain ⟨s, B, hs, hy⟩ := res40 y
  have hd : IDv ((40 : Nat) : Int) ((p : Int) - ((2 * (r * r) + 5 * (s * s) : Nat) : Int)) := by
    refine ⟨2 * (2 * ((r : Int) * A) + 40 * (A * A)) + 5 * (2 * ((s : Int) * B) + 40 * (B * B)), ?_⟩
    rw [← h, hx, hy, LibTwoSqJacobi.cast_add, LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul',
      LibGenus20.c2, LibGenus20.c5, c40]
    exact sh2 _ _ 40 A B
  have e := LibChi11.md_eq_of_idv (by decide) hd
  have t : ((Nat.beq (md 2 (md 40 (2 * (r * r) + 5 * (s * s)))) 0 || Nat.beq (md 5 (md 40 (2 * (r * r) + 5 * (s * s)))) 0)
      || inL (md 40 (2 * (r * r) + 5 * (s * s))) 7 13 23 37) = true :=
    allB_spec _ _ (allB_spec _ _ chk2_true r hr) s hs
  exact conclude e h2 h5 t

theorem not_both {p : Nat} {x y u v : Int} (h1 : gd1 5 x y = (p : Int)) (h2' : gd2 5 u v = (p : Int)) (h2 : ¬ 2 ∣ p) (h5 : ¬ 5 ∣ p) : False := by
  rcases inL_spec (gen1 h1 h2 h5) with a | a | a | a <;> rcases inL_spec (gen2 h2' h2 h5) with b | b | b | b <;>
    (rw [a] at b; exact absurd b (by decide))

end LibComp40

#print axioms LibComp40.gen1
#print axioms LibComp40.gen2
#print axioms LibComp40.not_both

#print axioms LibComp40.chk1_true
#print axioms LibComp40.chk2_true
#print axioms LibComp40.res40
#print axioms LibComp40.md2_of_md40
#print axioms LibComp40.md5_of_md40
#print axioms LibComp40.inL_spec
#print axioms LibComp40.conclude
#print axioms LibComp40.sh1
#print axioms LibComp40.sh2
#print axioms LibComp40.c10
#print axioms LibComp40.c40
