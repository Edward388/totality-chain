/-
  lib/Comp24.lean — T46 shared library (G1552a, discriminant −24, class number 2): the forms g₁ = x² + 6y²,
  g₂ = 2x² + 3y² (ideal I = (2, √−6), β = 2u + v√−6, N β = 2g₂), their composition and genus characters.

    comp11, comp12, comp12c, comp22, comp22c      g₁g₁ = g₁, g₁g₂ = g₂, g₂g₂ = g₁ (explicit bilinear maps)
    chk1_true, chk2_true    tables mod 24: g₁ ≡ 1, 7 and g₂ ≡ 5, 11 (mod 24) on values prime to 6
    gen1, gen2              g₁(x, y) = p, 2 ∤ p, 3 ∤ p ⇒ p ≡ 1, 7 (24);  g₂(x, y) = p ⇒ p ≡ 5, 11 (24)
    not_both                no p prime to 6 is represented by both
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Genus20

namespace LibComp24
open LibMod LibGcd LibChi11

def g1 (x y : Int) : Int := x * x + 6 * (y * y)
def g2 (x y : Int) : Int := 2 * (x * x) + 3 * (y * y)

theorem comp11 (x y x' y' : Int) : g1 x y * g1 x' y' = g1 (x * x' - 6 * (y * y')) (x * y' + y * x') := by unfold g1; lib_int
theorem comp12 (x y u v : Int) : g1 x y * g2 u v = g2 (x * u - 3 * (y * v)) (x * v + 2 * (y * u)) := by unfold g1 g2; lib_int
theorem comp12c (x y u v : Int) : g1 x y * g2 u v = g2 (x * u + 3 * (y * v)) (x * v - 2 * (y * u)) := by unfold g1 g2; lib_int
theorem comp22 (u v s t : Int) : g2 u v * g2 s t = g1 (2 * (u * s) - 3 * (v * t)) (u * t + v * s) := by unfold g1 g2; lib_int
theorem comp22c (u v s t : Int) : g2 u v * g2 s t = g1 (2 * (u * s) + 3 * (v * t)) (v * s - u * t) := by unfold g1 g2; lib_int

def chk1 : Bool := allB 24 (fun a => allB 24 (fun b =>
  let r := md 24 (a * a + 6 * (b * b))
  (Nat.beq (md 2 r) 0 || Nat.beq (md 3 r) 0) || Nat.beq r 1 || Nat.beq r 7))
def chk2 : Bool := allB 24 (fun a => allB 24 (fun b =>
  let r := md 24 (2 * (a * a) + 3 * (b * b))
  (Nat.beq (md 2 r) 0 || Nat.beq (md 3 r) 0) || Nat.beq r 5 || Nat.beq r 11))

set_option maxRecDepth 100000 in
theorem chk1_true : chk1 = true := by decide
set_option maxRecDepth 100000 in
theorem chk2_true : chk2 = true := by decide

theorem res24 (x : Int) : ∃ r : Nat, ∃ A : Int, r < 24 ∧ x = (r : Int) + 24 * A := by
  obtain ⟨xn, c, hc⟩ := res_nat (P := 24) (by decide) x
  have s := spec 24 xn
  have hr := md_lt (n := 24) (by decide) xn
  refine ⟨md 24 xn, (dv 24 xn : Int) - c, hr, ?_⟩
  have e : (xn : Int) = 24 * (dv 24 xn : Int) + (md 24 xn : Int) := congrArg (fun n : Nat => (n : Int)) s
  have hc' : (xn : Int) - x = 24 * c := hc
  have hx : x = (xn : Int) - 24 * c := by rw [← hc']; lib_int
  rw [hx, e]; lib_int

theorem md2_of_md24 (p : Nat) : md 2 p = md 2 (md 24 p) := by
  have s := spec 24 p
  have e : p = md 24 p + 2 * (12 * dv 24 p) := by
    have : md 24 p + 2 * (12 * dv 24 p) = 24 * dv 24 p + md 24 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem md3_of_md24 (p : Nat) : md 3 p = md 3 (md 24 p) := by
  have s := spec 24 p
  have e : p = md 24 p + 3 * (8 * dv 24 p) := by
    have : md 24 p + 3 * (8 * dv 24 p) = 24 * dv 24 p + md 24 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

theorem conclude {p r : Nat} (hr : md 24 p = r) (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) {A B : Nat}
    (t : ((Nat.beq (md 2 r) 0 || Nat.beq (md 3 r) 0) || Nat.beq r A || Nat.beq r B) = true) :
    md 24 p = A ∨ md 24 p = B := by
  rcases LibGenus20.or3' t with h | h | h
  · rcases LibGenus20.or2' h with h' | h'
    · exact absurd (dvd_of_md_zero (by rw [md2_of_md24, hr]; exact Nat.eq_of_beq_eq_true h')) h2
    · exact absurd (dvd_of_md_zero (by rw [md3_of_md24, hr]; exact Nat.eq_of_beq_eq_true h')) h3
  · exact Or.inl (hr.trans (Nat.eq_of_beq_eq_true h))
  · exact Or.inr (hr.trans (Nat.eq_of_beq_eq_true h))

theorem sh1 (r s T A B : Int) : g1 (r + T * A) (s + T * B) - (r * r + 6 * (s * s))
    = T * (2 * (r * A) + T * (A * A) + 6 * (2 * (s * B) + T * (B * B))) := by unfold g1; lib_int
theorem sh2 (r s T A B : Int) : g2 (r + T * A) (s + T * B) - (2 * (r * r) + 3 * (s * s))
    = T * (2 * (2 * (r * A) + T * (A * A)) + 3 * (2 * (s * B) + T * (B * B))) := by unfold g2; lib_int

theorem c6 : ((6 : Nat) : Int) = 6 := rfl
theorem c24 : ((24 : Nat) : Int) = 24 := rfl

theorem gen1 {x y : Int} {p : Nat} (h : g1 x y = (p : Int)) (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) :
    md 24 p = 1 ∨ md 24 p = 7 := by
  obtain ⟨r, A, hr, hx⟩ := res24 x
  obtain ⟨s, B, hs, hy⟩ := res24 y
  have hd : IDv ((24 : Nat) : Int) ((p : Int) - ((r * r + 6 * (s * s) : Nat) : Int)) := by
    refine ⟨2 * ((r : Int) * A) + 24 * (A * A) + 6 * (2 * ((s : Int) * B) + 24 * (B * B)), ?_⟩
    rw [← h, hx, hy, LibTwoSqJacobi.cast_add, LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul', c6, c24]
    exact sh1 _ _ 24 A B
  have e := LibChi11.md_eq_of_idv (by decide) hd
  have t : ((Nat.beq (md 2 (md 24 (r * r + 6 * (s * s)))) 0 || Nat.beq (md 3 (md 24 (r * r + 6 * (s * s)))) 0)
      || Nat.beq (md 24 (r * r + 6 * (s * s))) 1 || Nat.beq (md 24 (r * r + 6 * (s * s))) 7) = true :=
    allB_spec _ _ (allB_spec _ _ chk1_true r hr) s hs
  exact conclude (A := 1) (B := 7) e h2 h3 t

theorem gen2 {x y : Int} {p : Nat} (h : g2 x y = (p : Int)) (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) :
    md 24 p = 5 ∨ md 24 p = 11 := by
  obtain ⟨r, A, hr, hx⟩ := res24 x
  obtain ⟨s, B, hs, hy⟩ := res24 y
  have hd : IDv ((24 : Nat) : Int) ((p : Int) - ((2 * (r * r) + 3 * (s * s) : Nat) : Int)) := by
    refine ⟨2 * (2 * ((r : Int) * A) + 24 * (A * A)) + 3 * (2 * ((s : Int) * B) + 24 * (B * B)), ?_⟩
    rw [← h, hx, hy, LibTwoSqJacobi.cast_add, LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul',
      LibGenus20.c2, LibGenus20.c3, c24]
    exact sh2 _ _ 24 A B
  have e := LibChi11.md_eq_of_idv (by decide) hd
  have t : ((Nat.beq (md 2 (md 24 (2 * (r * r) + 3 * (s * s)))) 0 || Nat.beq (md 3 (md 24 (2 * (r * r) + 3 * (s * s)))) 0)
      || Nat.beq (md 24 (2 * (r * r) + 3 * (s * s))) 5 || Nat.beq (md 24 (2 * (r * r) + 3 * (s * s))) 11) = true :=
    allB_spec _ _ (allB_spec _ _ chk2_true r hr) s hs
  exact conclude (A := 5) (B := 11) e h2 h3 t

theorem not_both {p : Nat} {x y u v : Int} (h1 : g1 x y = (p : Int)) (h2' : g2 u v = (p : Int)) (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) : False := by
  rcases gen1 h1 h2 h3 with a | a <;> rcases gen2 h2' h2 h3 with b | b <;> (rw [a] at b; exact absurd b (by decide))

end LibComp24

#print axioms LibComp24.comp12
#print axioms LibComp24.comp22c
#print axioms LibComp24.gen1
#print axioms LibComp24.gen2
#print axioms LibComp24.not_both

#print axioms LibComp24.comp11
#print axioms LibComp24.comp12c
#print axioms LibComp24.comp22
#print axioms LibComp24.chk1_true
#print axioms LibComp24.chk2_true
#print axioms LibComp24.res24
#print axioms LibComp24.md2_of_md24
#print axioms LibComp24.md3_of_md24
#print axioms LibComp24.conclude
#print axioms LibComp24.sh1
#print axioms LibComp24.sh2
#print axioms LibComp24.c6
#print axioms LibComp24.c24
