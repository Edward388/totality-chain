/-
  ym/LinkOut — T45, CL1-b3, step 4b1: integrating the links of a product of plaquette weights one at a time, in any order.
    ev_sc      exchanging the links 0 and b, with values
    one_link   if P does not depend on the link b and H, as a function of the link b, is a fixed function g up to a left translation
               by a unit quaternion which may depend on the other links, then ∫ P H = (∫ g) ∫ P
    chain      **a product of factors, each with a link of its own that does not occur in the later factors, integrates to (∫ g)^n**
  This is integration along a maximal tree without fixing a gauge.  Lean 4 core only, no axioms.
-/
import ym.LeftInv
import ym.SwapBlk

namespace LinkOut

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LeftInv SwapBlk
open LinkIntegral (pwR)

/-! ## the entries of a configuration -/

def gt : List (Nat → Q) → Nat → (Nat → Q)
  | [], _ => fun _ => oneQ
  | σ :: _, 0 => σ
  | _ :: c, d + 1 => gt c d

def st : List (Nat → Q) → Nat → (Nat → Q) → List (Nat → Q)
  | [], _, _ => []
  | _ :: c, 0, σ => σ :: c
  | τ :: c, d + 1, σ => τ :: st c d σ

theorem gt_st : ∀ (c : List (Nat → Q)) (b : Nat) (σ : Nat → Q), b < c.length → gt (st c b σ) b = σ
  | [], b, _, h => absurd h (Nat.not_lt_zero b)
  | _ :: _, 0, _, _ => rfl
  | _ :: c, b + 1, σ, h => gt_st c b σ (Nat.lt_of_succ_lt_succ h)

theorem gt_ne : ∀ (c : List (Nat → Q)) (b d : Nat) (σ : Nat → Q), b ≠ d → gt (st c b σ) d = gt c d
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: c, b + 1, d + 1, σ, h => gt_ne c b d σ (fun e => h (congrArg Nat.succ e))

theorem st_len : ∀ (c : List (Nat → Q)) (b : Nat) (σ : Nat → Q), (st c b σ).length = c.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: c, b + 1, σ => congrArg Nat.succ (st_len c b σ)

/-- the configuration with σ at the link b, the other links given by c -/
def sc : Nat → (Nat → Q) → List (Nat → Q) → List (Nat → Q)
  | 0, σ, c => σ :: c
  | b + 1, σ, c => gt c b :: st c b σ

theorem sc_len (b : Nat) (σ : Nat → Q) (c : List (Nat → Q)) : (sc b σ c).length = c.length + 1 := by
  cases b with
  | zero => rfl
  | succ b => exact congrArg Nat.succ (st_len c b σ)

theorem val_gt : ∀ (c : List (Nat → Q)) (d r : Nat), r < 8 → valOf 8 c (d * 8 + r) = gt c d r
  | [], _, _, _ => rfl
  | σ :: c, 0, r, h => by
    rw [Nat.zero_mul, Nat.zero_add]
    show cond (Nat.blt r 8) (σ r) _ = σ r
    rw [HaarSwap.blt_t h]
    rfl
  | σ :: c, d + 1, r, h => by
    rw [show (d + 1) * 8 + r = 8 + (d * 8 + r) by lib_nat]
    show cond (Nat.blt (8 + (d * 8 + r)) 8) _ (valOf 8 c (8 + (d * 8 + r) - 8)) = gt c d r
    rw [HaarSwap.blt_f (Nat.le_add_right 8 _), LibNatSub.add_sub_l]
    exact val_gt c d r h

theorem dec8 : ∀ v : Nat, ∃ d r, r < 8 ∧ v = d * 8 + r
  | 0 => ⟨0, 0, Nat.succ_pos 7, rfl⟩
  | v + 1 => by
    obtain ⟨d, r, h, e⟩ := dec8 v
    cases Nat.lt_or_ge (r + 1) 8 with
    | inl g => exact ⟨d, r + 1, g, congrArg Nat.succ e⟩
    | inr g =>
      have q : r + 1 = 8 := Nat.le_antisymm h g
      refine ⟨d + 1, 0, Nat.succ_pos 7, ?_⟩
      rw [e, Nat.add_assoc, q, Nat.succ_mul]

/-- the exchange of the links 0 and b -/
def sP : Nat → MP → MP
  | 0, F => F
  | b + 1, F => swapP 8 0 (b + 1) F

theorem ev_sc (F : MP) (b : Nat) (σ : Nat → Q) (c : List (Nat → Q)) (hb : b < c.length + 1) : evC SU2.N (sP b F) (σ :: c) = evC SU2.N F (sc b σ c) := by
  cases b with
  | zero => rfl
  | succ b =>
    have h0 : 0 ≠ b + 1 := fun h => Nat.noConfusion h
    refine (ev_swapP (valOf 8 (σ :: c)) 8 0 (b + 1) F).trans (evP_ext (fun v => ?_) F)
    obtain ⟨d, r, hr, e⟩ := dec8 v
    rw [e, sw_dec 8 0 (b + 1) d r h0 hr]
    refine (val_gt (σ :: c) _ r hr).trans (Eq.trans ?_ (val_gt (sc (b + 1) σ c) d r hr).symm)
    refine congrFun ?_ r
    cases d with
    | zero =>
      rw [tau_a]
      rfl
    | succ d =>
      cases Nat.decEq b d with
      | isTrue h =>
        rw [← h, tau_b 0 (b + 1) h0]
        exact (gt_st c b σ (Nat.lt_of_succ_lt_succ hb)).symm
      | isFalse h =>
        rw [tau_id 0 (b + 1) (d + 1) (fun k => Nat.noConfusion k) (fun k => h (Nat.succ.inj k))]
        exact (gt_ne c b d σ h).symm

theorem int_sP (m b : Nat) (hb : b < m + 1) (F : MP) : integN SU2 haarSU2 (m + 1) (sP b F) = integN SU2 haarSU2 (m + 1) F := by
  cases b with
  | zero => rfl
  | succ b => exact integN_swapP SU2 haarSU2 (m + 1) 0 (b + 1) (Nat.succ_pos b) hb F

/-! ## one link -/

theorem int_eq (n : Nat) (F H : MP) (h : ∀ c : List (Nat → Q), c.length = n → UC c → evC SU2.N F c = evC SU2.N H c) :
    integN SU2 haarSU2 n F = integN SU2 haarSU2 n H :=
  ratO.le_antisymm _ _ (int_mono n F H (fun c hc hu => R2aAbs.leq ratR ratO _ _ (h c hc hu)))
    (int_mono n H F (fun c hc hu => R2aAbs.leq ratR ratO _ _ (h c hc hu).symm))

/-- F does not depend on the link b -/
def Ind (m b : Nat) (F : MP) : Prop := ∀ (c : List (Nat → Q)) (ρ ρ' : Nat → Q), c.length = m → UC c → n4 ρ = ratR.one → n4 ρ' = ratR.one →
  evC SU2.N F (sc b (qv ρ) c) = evC SU2.N F (sc b (qv ρ') c)

/-- F is the function g of the link b, up to a left translation -/
def Pv (m b : Nat) (g F : MP) : Prop := ∀ c : List (Nat → Q), c.length = m → UC c → ∃ τ, n4 τ = ratR.one ∧
  ∀ ρ, n4 ρ = ratR.one → evC SU2.N F (sc b (qv ρ) c) = evP (qv (lm τ ρ)) g

/-- the unit quaternion 1 -/
def e1 : Nat → Q
  | 0 => ratR.one
  | _ + 1 => ratR.zero

theorem e1_un : n4 e1 = ratR.one := by
  show ratR.add (ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.mul ratR.zero ratR.zero)) = ratR.one
  lib_ring

theorem sc0 (ρ : Nat → Q) (p : Q) (X : MP) : evP ρ (mpScale p [] X) = ratR.mul p (evP ρ X) := by
  rw [evP_scale]
  show ratR.mul (ratR.mul p ratR.one) _ = _
  lib_ring

theorem mom_sc (p : Q) (X : MP) : momP (mpScale p [] X) = ratR.mul p (momP X) := HaarLin.momP_scale p X

/-- the integral over one link of p · g(τ ·) -/
theorem part_pv (F g : MP) (c : List (Nat → Q)) (p : Q) (τ : Nat → Q) (hτ : n4 τ = ratR.one)
    (h : ∀ ρ, n4 ρ = ratR.one → evC SU2.N F (qv ρ :: c) = ratR.mul p (evP (qv (lm τ ρ)) g)) :
    evC SU2.N (partC SU2 haarSU2 F) c = ratR.mul p (haarSU2 g) := by
  rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok]
  refine Eq.trans ?_ (mom_sc p (subst quatSub g))
  refine (mom_shift τ hτ (mpScale p [] (subst quatSub g)) (subst quatSub (specH SU2.N (restV SU2 c) F))
    (MPIdent.vl_scale _ (m := []) (fun _ k => nomatch k) (MPIdent.vl_subst MPIdent.vl_quat _)) (MPIdent.vl_subst MPIdent.vl_quat _) (fun ρ hρ => ?_)).symm
  rw [sc0, evP_subst, ev_part, h ρ hρ]
  rfl

theorem part_const (F : MP) (c : List (Nat → Q)) (p : Q) (h : ∀ ρ, n4 ρ = ratR.one → evC SU2.N F (qv ρ :: c) = p) :
    evC SU2.N (partC SU2 haarSU2 F) c = p := by
  rw [part_pv F (mpC oneQ) c p e1 e1_un (fun ρ hρ => by
    rw [h ρ hρ, evP_C]
    show p = ratR.mul p ratR.one
    lib_ring), HaarOKSU2.haar_ok.norm]
  show ratR.mul p ratR.one = p
  lib_ring

/-- **one link** -/
theorem one_link (m b : Nat) (hb : b < m + 1) (P H g : MP) (hP : Ind m b P) (hH : Pv m b g H) :
    integN SU2 haarSU2 (m + 1) (mpMul H P) = ratR.mul (haarSU2 g) (integN SU2 haarSU2 (m + 1) P) := by
  rw [← int_sP m b hb (mpMul H P), ← int_sP m b hb P, integN_succ, integN_succ]
  refine Eq.trans ?_ (HaarGenS.integN_scale SU2 haarSU2 m (haarSU2 g) (partC SU2 haarSU2 (sP b P)))
  refine int_eq m _ _ (fun c hc hu => ?_)
  have hb' : b < c.length + 1 := by rw [hc]; exact hb
  obtain ⟨τ, hτ, hg⟩ := hH c hc hu
  rw [HaarGenE.evC_scale0 SU2]
  have a : evC SU2.N (partC SU2 haarSU2 (sP b P)) c = evC SU2.N P (sc b (qv e1) c) := part_const _ c _ (fun ρ hρ => by
    rw [ev_sc P b (qv ρ) c hb']
    exact hP c ρ e1 hc hu hρ e1_un)
  have d : evC SU2.N (partC SU2 haarSU2 (sP b (mpMul H P))) c = ratR.mul (evC SU2.N P (sc b (qv e1) c)) (haarSU2 g) := part_pv _ g c _ τ hτ (fun ρ hρ => by
    rw [ev_sc (mpMul H P) b (qv ρ) c hb', evC_mul SU2, hg ρ hρ, hP c ρ e1 hc hu hρ e1_un]
    exact ratR.mul_comm _ _)
  refine d.trans (Eq.trans (ratR.mul_comm _ _) ?_)
  exact congrArg (ratR.mul (haarSU2 g)) a.symm

/-! ## a product of factors with links of their own -/

def prd : List (Nat × MP) → MP
  | [] => mpC oneQ
  | q :: r => mpMul q.2 (prd r)

/-- the link of every factor does not occur in the later factors -/
def Good (m : Nat) (g : MP) : List (Nat × MP) → Prop
  | [] => True
  | q :: r => (q.1 < m + 1 ∧ Pv m q.1 g q.2 ∧ ∀ p, p ∈ r → Ind m q.1 p.2) ∧ Good m g r

theorem ind_prd (m b : Nat) : ∀ l : List (Nat × MP), (∀ p, p ∈ l → Ind m b p.2) → Ind m b (prd l)
  | [], _ => fun c ρ ρ' _ _ _ _ => (evP_C _ _).trans (evP_C _ _).symm
  | q :: r, h => fun c ρ ρ' hc hu hρ hρ' => by
    show evC SU2.N (mpMul q.2 (prd r)) _ = evC SU2.N (mpMul q.2 (prd r)) _
    rw [evC_mul SU2, evC_mul SU2, h q (List.Mem.head _) c ρ ρ' hc hu hρ hρ', ind_prd m b r (fun p hp => h p (List.Mem.tail _ hp)) c ρ ρ' hc hu hρ hρ']

/-- **integration along a tree** -/
theorem chain (m : Nat) (g : MP) : ∀ l : List (Nat × MP), Good m g l → integN SU2 haarSU2 (m + 1) (prd l) = pwR ratR (haarSU2 g) l.length
  | [], _ => HaarGenE.integN_one SU2 haarSU2 HaarOKSU2.haar_ok (m + 1)
  | q :: r, h => by
    show integN SU2 haarSU2 (m + 1) (mpMul q.2 (prd r)) = _
    rw [one_link m q.1 h.1.1 (prd r) q.2 g (ind_prd m q.1 r h.1.2.2) h.1.2.1, chain m g r h.2]
    first
      | rfl
      | exact ratR.mul_comm _ _

end LinkOut

#print axioms LinkOut.ev_sc
#print axioms LinkOut.one_link
#print axioms LinkOut.chain
