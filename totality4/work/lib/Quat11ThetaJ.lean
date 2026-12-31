/-
  lib/Quat11ThetaJ.lean — T46 shared library (G2196, for agent1 T51/G4 (E1b) theta series of the second class):
  the non-principal left ideal J = Λ(θ + j) + 2Λ of Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1) has exactly 0, 12, 12, 12
  elements of norm 2, 4, 6, 8 — the coefficients r₂(1), r₂(2), r₂(3), r₂(4) of θ_J(q) = Σ q^(N(x)/N(J)) = 1 + 12q² + 12q³
  + 12q⁴ + …  (agent1 E1b: θ₂ = 1, 0, 12, 12, …).
    ev_ex               ev n = true ⇒ n = 2m
    half                ev |d| = true ⇒ d = 2k
    inJB, inJ_sound, inJ_complete     a decided membership test for Λx + 2Λ (sound and complete)
    rJ                  the elements of J of norm n in the box (a filtered list), with
    rJ_complete, rJ_sound             x ∈ J, N(x) = n ⇒ x ∈ rJ;  x ∈ rJ ⇒ x ∈ J and N(x) = n
    r4, r6, r8, r2      lengths 12, 12, 12, 0 (decide)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11ModP

namespace LibQuat11ThetaJ
open DetChain LibCDQuat LibQuadT LibQuatIdeal LibQuat11Units LibQuat11Assoc LibQuat11Enum LibQuat11NonPrin
  LibQuat11Ideals2 LibQuat11ModP

theorem ev_ex : ∀ n : Nat, ev n = true → ∃ m, n = 2 * m
  | 0, _ => ⟨0, rfl⟩
  | 1, h => Bool.noConfusion h
  | n + 2, h => by
    have h' : ev n = true := by
      have e : ev (n + 2) = ev n := by show (!(!(ev n))) = ev n; exact nn _
      rw [← e]; exact h
    obtain ⟨m, hm⟩ := ev_ex n h'
    exact ⟨m + 1, by rw [hm]; lib_nat⟩

theorem half {d : Int} (h : ev d.natAbs = true) : ∃ k, d = 2 * k := by
  obtain ⟨m, hm⟩ := ev_ex _ h
  cases LibQuat11Enum.abs_eq hm with
  | inl e => exact ⟨(m : Int), by rw [e]; rfl⟩
  | inr e => exact ⟨-(m : Int), by rw [e]; show -(((2 * m : Nat)) : Int) = 2 * -(m : Int); rw [show ((2 * m : Nat) : Int) = 2 * (m : Int) from rfl]; lib_int⟩

def evD (v t : El) : Bool :=
  ev (t.1.1 - v.1.1).natAbs && ev (t.1.2 - v.1.2).natAbs && ev (t.2.1 - v.2.1).natAbs && ev (t.2.2 - v.2.2).natAbs

def inJB (x t : El) : Bool := anyL (fun y0 => evD (qm L11 cc y0 x) t) box2

theorem and4 {a b c d : Bool} (h : (a && b && c && d) = true) : a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact absurd h (by decide)

/-- **Soundness of the test.** -/
theorem inJ_sound {x t : El} (h : inJB x t = true) : Mem x t := by
  obtain ⟨y0, _, hy⟩ := anyL_spec _ h
  obtain ⟨e1, e2, e3, e4⟩ := and4 hy
  obtain ⟨k1, h1⟩ := half e1
  obtain ⟨k2, h2⟩ := half e2
  obtain ⟨k3, h3⟩ := half e3
  obtain ⟨k4, h4⟩ := half e4
  refine ⟨y0, ((k1, k2), (k3, k4)), ?_⟩
  rw [two_coord]
  generalize qm L11 cc y0 x = v at h1 h2 h3 h4
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := t
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := v
  show ((t1, t2), (t3, t4)) = ((v1 + (2 * k1 + -(3 * (0 * k2))), v2 + (2 * k2 + 0 * k1 + 1 * (0 * k2))),
    (v3 + (2 * k3 + -(3 * (0 * k4))), v4 + (2 * k4 + 0 * k3 + 1 * (0 * k4))))
  change t1 - v1 = 2 * k1 at h1; change t2 - v2 = 2 * k2 at h2
  change t3 - v3 = 2 * k3 at h3; change t4 - v4 = 2 * k4 at h4
  exact pair_eq (pair_eq (by rw [← h1]; lib_int) (by rw [← h2]; lib_int)) (pair_eq (by rw [← h3]; lib_int) (by rw [← h4]; lib_int))

theorem anyL_of {X : Type} (p : X → Bool) {x : X} : ∀ {l : List X}, x ∈ l → p x = true → anyL p l = true
  | _ :: _, .head _, hp => by show (_ || _) = true; rw [hp]; rfl
  | y :: _, .tail _ hm, hp => by show (p y || _) = true; rw [anyL_of p hm hp]; cases p y <;> rfl

/-- **Completeness of the test.** -/
theorem inJ_complete {x t : El} (h : Mem x t) : inJB x t = true := by
  obtain ⟨y, z, hw⟩ := h
  obtain ⟨y0, U, h0, e⟩ := reduce x y z
  rw [e, two_coord] at hw
  refine anyL_of _ h0 ?_
  generalize qm L11 cc y0 x = v at hw
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := t
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := v
  have q1 : t1 - v1 = 2 * U.1.1 := by
    have c : t1 = v1 + (2 * U.1.1 + -(3 * (0 * U.1.2))) := congrArg (fun p : El => p.1.1) hw
    rw [c]; lib_int
  have q2 : t2 - v2 = 2 * U.1.2 := by
    have c : t2 = v2 + (2 * U.1.2 + 0 * U.1.1 + 1 * (0 * U.1.2)) := congrArg (fun p : El => p.1.2) hw
    rw [c]; lib_int
  have q3 : t3 - v3 = 2 * U.2.1 := by
    have c : t3 = v3 + (2 * U.2.1 + -(3 * (0 * U.2.2))) := congrArg (fun p : El => p.2.1) hw
    rw [c]; lib_int
  have q4 : t4 - v4 = 2 * U.2.2 := by
    have c : t4 = v4 + (2 * U.2.2 + 0 * U.2.1 + 1 * (0 * U.2.2)) := congrArg (fun p : El => p.2.2) hw
    rw [c]; lib_int
  show (ev (t1 - v1).natAbs && ev (t2 - v2).natAbs && ev (t3 - v3).natAbs && ev (t4 - v4).natAbs) = true
  rw [q1, q2, q3, q4, LibQuat11N3.abs_two, LibQuat11N3.abs_two, LibQuat11N3.abs_two, LibQuat11N3.abs_two,
    ev_two, ev_two, ev_two, ev_two]; rfl

/-- the elements of J = Λg₁ + 2Λ of norm n in the box -/
def rJ (n : Int) (K : Nat) : List El := flt (inJB g1) (normL n K)

theorem rJ_complete {a b d e : Int} {n K : Nat} (hm : Mem g1 ((a, b), (d, e))) (h : en a b + en d e = Int.ofNat n)
    (hK : 12 * n < 11 * ((K + 1) * (K + 1))) : ((a, b), (d, e)) ∈ rJ (Int.ofNat n) K :=
  mem_flt _ (complete h hK) (inJ_complete hm)

theorem rJ_sound {t : El} {n : Int} {K : Nat} (h : t ∈ rJ n K) : Mem g1 t ∧ en t.1.1 t.1.2 + en t.2.1 t.2.2 = n := by
  have hl := flt_sound _ h
  exact ⟨inJ_sound hl, sound (K := K) (sub_flt h)⟩
where
  sub_flt {t : El} {n : Int} {K : Nat} (h : t ∈ flt (inJB g1) (normL n K)) : t ∈ normL n K := sub _ h
  sub {X : Type} {p : X → Bool} {x : X} : ∀ (l : List X), x ∈ flt p l → x ∈ l
    | [], h => nomatch h
    | y :: l, h => by
      have h' : x ∈ cond (p y) (y :: flt p l) (flt p l) := h
      cases hy : p y with
      | true =>
        rw [hy] at h'
        cases h' with
        | head => exact List.Mem.head _
        | tail _ t => exact List.Mem.tail _ (sub l t)
      | false => rw [hy] at h'; exact List.Mem.tail _ (sub l h')

theorem r2 : (rJ 2 1).length = 0 := by decide +kernel
theorem r4 : (rJ 4 2).length = 12 := by decide +kernel
theorem r6 : (rJ 6 2).length = 12 := by decide +kernel
theorem r8 : (rJ 8 2).length = 12 := by decide +kernel

end LibQuat11ThetaJ

#print axioms LibQuat11ThetaJ.ev_ex
#print axioms LibQuat11ThetaJ.half
#print axioms LibQuat11ThetaJ.inJ_sound
#print axioms LibQuat11ThetaJ.inJ_complete
#print axioms LibQuat11ThetaJ.rJ_complete
#print axioms LibQuat11ThetaJ.rJ_sound
#print axioms LibQuat11ThetaJ.r4
#print axioms LibQuat11ThetaJ.r6
#print axioms LibQuat11ThetaJ.r8
#print axioms LibQuat11ThetaJ.r2

#print axioms LibQuat11ThetaJ.and4
#print axioms LibQuat11ThetaJ.anyL_of
