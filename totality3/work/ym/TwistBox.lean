/-
  ym/TwistBox — T45, CL1-a: the twisted Wilson partition functions behind the coupling t_k, on the periodic box
      2^k × 2^k × 2^k × 2^(k+1)     (directions 0, 1, 2, 3; the areas of the planes (0,1) and (2,3) are different).
  For a list F of planes the plaquettes of a plane (μ,ν) of F at the sites with x_μ = x_ν = 0 carry the sign −1 (one plaquette in every
  (μ,ν)-section of the box): the weight of the SU(2) theory with center flux −1 through the planes of F.
    idx, idx_lt      the links are numbered below nL k
    plq, plq_lt      the plaquettes with their signs; their links are links of the box
    YF               β Σ_p s_p w_p
    TZ               n! times the truncated partition function of order n
    tz_pos           **TZ is positive at every even order, for every F and every β** (so the ratio below is a ratio of nonzero numbers)
    ratT             the ratio TZ {(0,1),(2,3)} / TZ {(0,1)}, whose −log is the coupling 1/t_k in the plan of CL1
  Definitions and their well-definedness only; no bound of the ratio is stated here.  Lean 4 core only, no axioms.
-/
import ym.EvenLow
import ym.LinkW

namespace TwistBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing PlaqW

/-- a site: four coordinates -/
abbrev St := Nat × Nat × Nat × Nat

/-- the next coordinate on a circle of length s -/
def inc (s x : Nat) : Nat := if x + 1 = s then 0 else x + 1

theorem inc_lt (s x : Nat) (h : x < s) : inc s x < s := by
  unfold inc
  cases Nat.lt_or_ge (x + 1) s with
  | inl g =>
    rw [if_neg (fun e => by rw [e] at g; exact Nat.lt_irrefl _ g)]
    exact g
  | inr g =>
    rw [if_pos (Nat.le_antisymm h g)]
    exact Nat.lt_of_le_of_lt (Nat.zero_le x) h

/-- the neighbour of z in direction μ -/
def up (k : Nat) (z : St) : Nat → St
  | 0 => (inc (2 ^ k) z.1, z.2.1, z.2.2.1, z.2.2.2)
  | 1 => (z.1, inc (2 ^ k) z.2.1, z.2.2.1, z.2.2.2)
  | 2 => (z.1, z.2.1, inc (2 ^ k) z.2.2.1, z.2.2.2)
  | _ + 3 => (z.1, z.2.1, z.2.2.1, inc (2 ^ (k + 1)) z.2.2.2)

/-- the coordinate μ of z -/
def co (z : St) : Nat → Nat
  | 0 => z.1
  | 1 => z.2.1
  | 2 => z.2.2.1
  | _ + 3 => z.2.2.2

def InB (k : Nat) (z : St) : Prop := z.1 < 2 ^ k ∧ z.2.1 < 2 ^ k ∧ z.2.2.1 < 2 ^ k ∧ z.2.2.2 < 2 ^ (k + 1)

theorem up_in (k : Nat) (z : St) (h : InB k z) : ∀ μ, InB k (up k z μ)
  | 0 => ⟨inc_lt _ _ h.1, h.2⟩
  | 1 => ⟨h.1, inc_lt _ _ h.2.1, h.2.2⟩
  | 2 => ⟨h.1, h.2.1, inc_lt _ _ h.2.2.1, h.2.2.2⟩
  | _ + 3 => ⟨h.1, h.2.1, h.2.2.1, inc_lt _ _ h.2.2.2⟩

/-- the number of the link (z, μ) -/
def idx (k : Nat) (z : St) (μ : Nat) : Nat := (((z.1 * 2 ^ k + z.2.1) * 2 ^ k + z.2.2.1) * 2 ^ (k + 1) + z.2.2.2) * 4 + μ

/-- the number of links -/
def nL (k : Nat) : Nat := 2 ^ k * 2 ^ k * 2 ^ k * 2 ^ (k + 1) * 4

theorem mix (a A b B : Nat) (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : a * B + b < a * B + B := Nat.add_lt_add_left hb _
  have h2 : (a + 1) * B ≤ A * B := Nat.mul_le_mul ha (Nat.le_refl B)
  rw [show (a + 1) * B = a * B + B by lib_nat] at h2
  exact Nat.lt_of_lt_of_le h1 h2

theorem idx_lt (k : Nat) (z : St) (μ : Nat) (h : InB k z) (hμ : μ < 4) : idx k z μ < nL k :=
  mix _ _ _ _ (mix _ _ _ _ (mix _ _ _ _ (mix _ _ _ _ h.1 h.2.1) h.2.2.1) h.2.2.2) hμ

/-! ## the lists -/

def rg : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rg n

theorem rg_lt : ∀ n x, x ∈ rg n → x < n
  | 0, _, h => nomatch h
  | n + 1, x, h => by
    cases h with
    | head => exact Nat.lt_succ_self n
    | tail _ h' => exact Nat.lt_succ_of_lt (rg_lt n x h')

def fm {A B : Type} (f : A → List B) : List A → List B
  | [] => []
  | a :: l => f a ++ fm f l

theorem mem_fm {A B : Type} (f : A → List B) (b : B) : ∀ l, b ∈ fm f l → ∃ a, a ∈ l ∧ b ∈ f a
  | [], h => nomatch h
  | a :: l, h => by
    cases MPIdent.mem_app_or h with
    | inl h1 => exact ⟨a, List.Mem.head l, h1⟩
    | inr h2 =>
      obtain ⟨c, hc, hb⟩ := mem_fm f b l h2
      exact ⟨c, List.Mem.tail _ hc, hb⟩

/-- the sites of the box -/
def sts (k : Nat) : List St :=
  fm (fun a => fm (fun b => fm (fun c => fm (fun d => [(a, b, c, d)]) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k))

theorem sts_in (k : Nat) (z : St) (h : z ∈ sts k) : InB k z := by
  obtain ⟨a, ha, h⟩ := mem_fm _ _ _ h
  obtain ⟨b, hb, h⟩ := mem_fm _ _ _ h
  obtain ⟨c, hc, h⟩ := mem_fm _ _ _ h
  obtain ⟨d, hd, h⟩ := mem_fm _ _ _ h
  cases h with
  | head => exact ⟨rg_lt _ _ ha, rg_lt _ _ hb, rg_lt _ _ hc, rg_lt _ _ hd⟩
  | tail _ h' => nomatch h'

/-- the six planes -/
def pls : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem pls_lt : ∀ p, p ∈ pls → p.1 < 4 ∧ p.2 < 4 := fun p h => by
  cases h with
  | head => exact ⟨by decide, by decide⟩
  | tail _ h => cases h with
    | head => exact ⟨by decide, by decide⟩
    | tail _ h => cases h with
      | head => exact ⟨by decide, by decide⟩
      | tail _ h => cases h with
        | head => exact ⟨by decide, by decide⟩
        | tail _ h => cases h with
          | head => exact ⟨by decide, by decide⟩
          | tail _ h => cases h with
            | head => exact ⟨by decide, by decide⟩
            | tail _ h => nomatch h

def inF (p : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | q :: F => (Nat.beq p.1 q.1 && Nat.beq p.2 q.2) || inF p F

/-- the sign of the plaquette (z, p): −1 on the stack x_μ = x_ν = 0 of a plane of F -/
def sg (F : List (Nat × Nat)) (z : St) (p : Nat × Nat) : Q :=
  cond (inF p F && (Nat.beq (co z p.1) 0 && Nat.beq (co z p.2) 0)) (ratR.neg ratR.one) ratR.one

/-- the plaquettes with their signs: s, and the links (z,μ), (z+μ,ν), (z+ν,μ), (z,ν) -/
def plq (F : List (Nat × Nat)) (k : Nat) : List (Q × Nat × Nat × Nat × Nat) :=
  fm (fun z => fm (fun p => [(sg F z p, idx k z p.1, idx k (up k z p.1) p.2, idx k (up k z p.2) p.1, idx k z p.2)]) pls) (sts k)

/-- **the links of every plaquette are links of the box** -/
theorem plq_lt (F : List (Nat × Nat)) (k : Nat) (e : Q × Nat × Nat × Nat × Nat) (h : e ∈ plq F k) :
    e.2.1 < nL k ∧ e.2.2.1 < nL k ∧ e.2.2.2.1 < nL k ∧ e.2.2.2.2 < nL k := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨p, hp, h⟩ := mem_fm _ _ _ h
  have a := sts_in k z hz
  have b := pls_lt p hp
  cases h with
  | head => exact ⟨idx_lt k _ _ a b.1, idx_lt k _ _ (up_in k z a _) b.2, idx_lt k _ _ (up_in k z a _) b.1, idx_lt k _ _ a b.2⟩
  | tail _ h' => nomatch h'

/-! ## the partition functions -/

/-- β Σ s_p w_p over a list -/
def YL (N : Nat) (β : Q) : List (Q × Nat × Nat × Nat × Nat) → MP
  | [] => mpC ratR.zero
  | e :: r => mpAdd (mpMul (mpC (ratR.mul β e.1)) (wM N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (YL N β r)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

def YF (F : List (Nat × Nat)) (k : Nat) (β : Q) : MP := YL G.N β (plq F k)

/-- n! times the truncated partition function of order n with the twists F -/
def TZ (F : List (Nat × Nat)) (k : Nat) (β : Q) (n : Nat) : Q :=
  (HaarGenE.haarGen G h hh (nL k)).I (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh (nL k)) (YF G F k β) n)

/-- **the partition functions are positive at every even order** -/
theorem tz_pos (F : List (Nat × Nat)) (k : Nat) (β : Q) (m : Nat) : YMChain.Pos ratR ratO (TZ G h hh F k β (2 * m + 2)) :=
  (EvenLow.I_low ratR ratO (HaarGenE.haarGen G h hh (nL k)) one_nn HaarGenS.one_ne (YF G F k β) m).2

/-- the ratio of the doubly twisted and the simply twisted partition function -/
def ratT (k : Nat) (β : Q) (n : Nat) : Q := qdiv (TZ G h hh [(0, 1), (2, 3)] k β n) (TZ G h hh [(0, 1)] k β n)

/-- the ratio is the solution of r · Z{(0,1)} = Z{(0,1),(2,3)} -/
theorem ratT_mul (k : Nat) (β : Q) (m : Nat) :
    ratR.mul (ratT G h hh k β (2 * m + 2)) (TZ G h hh [(0, 1)] k β (2 * m + 2)) = TZ G h hh [(0, 1), (2, 3)] k β (2 * m + 2) := by
  have i := mul_invQ _ (tz_pos G h hh [(0, 1)] k β m).2
  have i' : ratR.mul (TZ G h hh [(0, 1)] k β (2 * m + 2)) (invQ (TZ G h hh [(0, 1)] k β (2 * m + 2))) = ratR.one := i
  show ratR.mul (ratR.mul (TZ G h hh [(0, 1), (2, 3)] k β (2 * m + 2)) (invQ (TZ G h hh [(0, 1)] k β (2 * m + 2)))) _ = _
  generalize invQ (TZ G h hh [(0, 1)] k β (2 * m + 2)) = v at i' ⊢
  generalize TZ G h hh [(0, 1)] k β (2 * m + 2) = a at i' ⊢
  generalize TZ G h hh [(0, 1), (2, 3)] k β (2 * m + 2) = b
  refine Eq.trans (b := ratR.mul b (ratR.mul a v)) (by lib_ring) ?_
  rw [i']
  lib_ring

end

end TwistBox

#print axioms TwistBox.idx_lt
#print axioms TwistBox.sts_in
#print axioms TwistBox.plq_lt
#print axioms TwistBox.tz_pos
#print axioms TwistBox.ratT_mul
