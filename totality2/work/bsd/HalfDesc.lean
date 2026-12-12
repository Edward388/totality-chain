/-
  bsd/HalfDesc.lean — T39 goal G906a4-3d2e-2: the descent assembled. Points are reduced models (u/d², v/d³) of
  y² = x³ − n²x (d > 0, su + td = 1); NT = such a point with v ≠ 0; μ = u² + d⁴ (natural numbers).
  If every NT point has trivial 2-descent image (u = α², u ∓ nd² squares, α ≠ 0) and no NT point has μ ≤ B, where
  (2c)² ≤ B, c = 8n⁴, then there is no NT point (no_point; DescNat.descent with half_step2 + HalfMu.mu_step).
    le_one, pos_le, not_one_zero, sq_nat, r_ne, half_step2, mu_half, no_point
  Lean 4 core plus bsd/HalfStep, bsd/HalfMu, bsd/DescNat.
-/
import bsd.HalfStep
import bsd.HalfMu
import bsd.DescNat

namespace HalfDesc
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

theorem le_one (m : Nat) : Le intR intCone intR.one (Int.ofNat (m + 1)) :=
  ⟨Int.ofNat m, ⟨m, rfl⟩, congrArg Int.ofNat (Nat.add_comm 1 m)⟩

theorem pos_le : ∀ (N : Nat), 0 < N → Le intR intCone intR.one (Int.ofNat N)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | m + 1, _ => le_one m

theorem not_one_zero (h : Le intR intCone intR.one 0) : False :=
  match h with
  | ⟨_, ⟨m, hm⟩, e⟩ => by
    rw [hm] at e
    have e2 : Int.ofNat (1 + m) = Int.ofNat 0 := e
    have e3 : 1 + m = 0 := Int.ofNat.inj e2
    rw [Nat.add_comm] at e3
    exact Nat.noConfusion e3

theorem sq_nat : ∀ x : Int, x * x = Int.ofNat (x.natAbs * x.natAbs)
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

theorem r_ne (α n p r : Int) (D d : Nat) (hD : 0 < D) (hd : 0 < d) (hn : Le intR intCone intR.one (intR.mul n n))
    (hx : α * (2 * r * Int.ofNat D) = (p * p + n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) * Int.ofNat d) :
    r ≠ 0 := fun e => by
  rw [e] at hx
  have h0 : (p * p + n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) * Int.ofNat d = 0 := by
    rw [← hx]; lib_int
  have hs : p * p + n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D)) = 0 :=
    match int_noZD _ _ h0 with
    | Or.inl h => h
    | Or.inr h => absurd h (RedPt.ne_of_pos hd)
  have l1 : Le intR intCone intR.one (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D)) :=
    pos_le (D * D * (D * D)) (Nat.mul_pos (Nat.mul_pos hD hD) (Nat.mul_pos hD hD))
  have l2 := TriadBound.le_mul_both intR intCone _ _ _ _ ⟨1, rfl⟩ ⟨D * D * (D * D), rfl⟩ hn l1
  have l3 : Le intR intCone (intR.mul (intR.mul n n) (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D)))
      (p * p + n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) :=
    ⟨p * p, nn_sq' p, by show n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D)) + p * p = _; lib_int⟩
  have l4 := le_trans' intR intCone _ _ _ l2 l3
  rw [hs] at l4
  exact not_one_zero l4

theorem half_step2 (u α β γ n s t : Int) (d : Nat) (c : Nat) (hd : 0 < d)
    (hb : s * u + t * Int.ofNat d = 1) (hα : α * α = u) (hα0 : α ≠ 0)
    (hβ : β * β = α * α - n * (Int.ofNat d * Int.ofNat d)) (hγ : γ * γ = α * α + n * (Int.ofNat d * Int.ofNat d))
    (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c) (hn : Le intR intCone intR.one (intR.mul n n)) :
    ∃ (p r : Int) (D : Nat) (s' t' A : Int), 0 < D ∧ s' * p + t' * Int.ofNat D = 1 ∧
      r * r = p * (p * p - n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) ∧
      NN A ∧ A * A = u ∧
      Le intR intCone (p * p) (intR.mul (8 * (n * n * (n * n))) A) ∧
      Le intR intCone ((Int.ofNat D * Int.ofNat D) * (Int.ofNat D * Int.ofNat D)) (intR.mul (8 * (n * n * (n * n))) A) ∧
      r ≠ 0 := by
  have heq := HalfInt.half_on α β γ n (Int.ofNat d) hβ hγ
  obtain ⟨L, D, p, r, a, b, hL, hD, hdl, hW, hZ, hbz, hcur⟩ := RedPt.red_pt _ _ n d hd heq
  have hdbl := HalfInt.half_dbl α β γ n (Int.ofNat d) hβ hγ
  have hLne : Int.ofNat L ≠ 0 := RedPt.ne_of_pos hL
  have hdD : Int.ofNat d = Int.ofNat L * Int.ofNat D := by rw [hdl]; rfl
  rw [hW, hZ, hdD, RedPt.cast_mul, RedPt.cast_mul, RedPt.cast_mul] at hdbl
  have hx := HalfStep.dbl_eq α n p r (Int.ofNat L) (Int.ofNat D) hLne hdbl
  rw [← hdD] at hx
  have hr0 := r_ne α n p r D d hD hd hn hx
  have hB0 : Int.ofNat d ≠ 0 := RedPt.ne_of_pos hd
  have hPz : (s * α) * α + t * Int.ofNat d = 1 := by rw [← hb, ← hα]; lib_int
  cases nn_or_neg α with
  | inl hpos =>
    have st := HalfStep.step_signed p (Int.ofNat D) r α n (s * α) t b (a * Int.ofNat D) (Int.ofNat d) c hbz hcur hPz hpos hα0
      hB0 hx hc hc0 hn
    exact ⟨p, r, D, b, a * Int.ofNat D, α, hD, hbz, hcur, hpos, hα, st.1, st.2, hr0⟩
  | inr hneg =>
    have hA0 : -α ≠ 0 := fun e => hα0 (by rw [show α = -(-α) by lib_int, e]; rfl)
    have hv : (-r) * (-r) = p * (p * p - n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) := by
      rw [← hcur]; lib_int
    have hP' : (-(s * α)) * (-α) + t * Int.ofNat d = 1 := by rw [← hPz]; lib_int
    have hx' : (-α) * (2 * (-r) * Int.ofNat D)
        = (p * p + n * n * (Int.ofNat D * Int.ofNat D * (Int.ofNat D * Int.ofNat D))) * Int.ofNat d := by
      rw [← hx]; lib_int
    have st := HalfStep.step_signed p (Int.ofNat D) (-r) (-α) n (-(s * α)) t b (a * Int.ofNat D) (Int.ofNat d) c hbz hv hP'
      hneg hA0 hB0 hx' hc hc0 hn
    exact ⟨p, r, D, b, a * Int.ofNat D, -α, hD, hbz, hcur, hneg, by rw [← hα]; lib_int, st.1, st.2, hr0⟩


/-- The measure μ = u² + d⁴ of a reduced point. -/
structure Pt where
  u : Int
  d : Nat
  v : Int

def NT (n : Int) (P : Pt) : Prop :=
  0 < P.d ∧ (∃ s t : Int, s * P.u + t * Int.ofNat P.d = 1) ∧
    P.v * P.v = P.u * (P.u * P.u - n * n * (Int.ofNat P.d * Int.ofNat P.d * (Int.ofNat P.d * Int.ofNat P.d))) ∧ P.v ≠ 0

def mu (P : Pt) : Nat := P.u.natAbs * P.u.natAbs + P.d * P.d * (P.d * P.d)

theorem mu_half (p u A : Int) (D d c : Nat)
    (hp : Le intR intCone (p * p) (intR.mul (Int.ofNat c) A))
    (hDb : Le intR intCone ((Int.ofNat D * Int.ofNat D) * (Int.ofNat D * Int.ofNat D)) (intR.mul (Int.ofNat c) A))
    (hA : A * A = u) (nA : NN A) (hA0 : A ≠ 0) :
    mu ⟨p, D, 0⟩ * mu ⟨p, D, 0⟩ ≤ (c + c) * (c + c) * mu ⟨u, d, 0⟩ := by
  have hu : Le intR intCone intR.one u := by
    match nA with
    | ⟨k, hk⟩ =>
      rw [← hA, hk]
      cases k with
      | zero => exact absurd hk hA0
      | succ j => exact pos_le ((j + 1) * (j + 1)) (Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j))
  have m := HalfMu.mu_step intR intCone (p * p) ((Int.ofNat D * Int.ofNat D) * (Int.ofNat D * Int.ofNat D)) A u
    (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d)) (Int.ofNat c) hp hDb hA nA ⟨c, rfl⟩ (nn_sq' p)
    ⟨D * D * (D * D), rfl⟩ hu ⟨d * d * (d * d), rfl⟩
  have eu : intR.mul u u = Int.ofNat (u.natAbs * u.natAbs) := sq_nat u
  rw [sq_nat p, eu] at m
  exact HalfMu.le_nat _ _ m

theorem no_point (n : Int) (c B : Nat) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c)
    (hn : Le intR intCone intR.one (intR.mul n n)) (hKB : (c + c) * (c + c) ≤ B)
    (img : ∀ P, NT n P → ∃ α β γ : Int, α * α = P.u ∧ α ≠ 0 ∧
      β * β = α * α - n * (Int.ofNat P.d * Int.ofNat P.d) ∧ γ * γ = α * α + n * (Int.ofNat P.d * Int.ofNat P.d))
    (box : ∀ Q, NT n Q → mu Q ≤ B → False) (P : Pt) : ¬ NT n P :=
  DescNat.descent mu (NT n) ((c + c) * (c + c)) B hKB (fun P hP _ =>
    match img P hP, hP with
    | ⟨α, β, γ, hα, hα0, hβ, hγ⟩, ⟨hd, ⟨s, t, hb⟩, _, _⟩ =>
      match half_step2 P.u α β γ n s t P.d c hd hb hα hα0 hβ hγ hc hc0 hn with
      | ⟨p, r, D, s', t', A, hD, hb', hcur, nA, hA, hp, hDb, hr0⟩ => by
        have hA0 : A ≠ 0 := fun e => hα0 (by
          have h1 : α * α = 0 := by rw [hα, ← hA, e]; rfl
          exact match int_noZD _ _ h1 with
            | Or.inl h => h
            | Or.inr h => h)
        rw [hc] at hp hDb
        refine ⟨⟨p, D, r⟩, ⟨hD, ⟨s', t', hb'⟩, hcur, hr0⟩, ?_⟩
        exact mu_half p P.u A D P.d c hp hDb hA nA hA0) box P

end HalfDesc

#print axioms HalfDesc.le_one
#print axioms HalfDesc.pos_le
#print axioms HalfDesc.not_one_zero
#print axioms HalfDesc.sq_nat
#print axioms HalfDesc.r_ne
#print axioms HalfDesc.half_step2
#print axioms HalfDesc.mu_half
#print axioms HalfDesc.no_point
