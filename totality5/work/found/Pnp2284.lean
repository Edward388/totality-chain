/-
  T330 piece 2284. found/Pnp2284 (written by window 4 for window 5, request R1 of 2026-12-20 08:36 PST) -- the no-instance side of the
  oracle verifier with a fourth block.
  flat4 reads the three oracle blocks (Pnp2265.flatA) from the first N3 field points and a fourth test T4 from
  the remaining N4 points (window 4's interpolation test repeated 40 (D + 1) times, read from flat points).
  On decoded random bits the four-block count is at most the field count (dec_exact), which splits into an outer
  sum over the three blocks and an inner sum over the fourth (tsum_split). If one of the three oracle bounds
  holds (and c1-c3), the three-block part rejects half (gap1-gap3 with and3_flat, then and_sum_l); otherwise the
  fourth test rejects half of its points (and_sum_r). four_half_or is the general statement, r1_orc feeds it
  orc_no: hdich is window 4's low_dich after the bridges (left: a low-degree P within B points of O, through
  Pnp2258.hB_of_cntB; right: the repeated test count).
    * flat4, cnt_and_r, and_sum_l, and_sum_r, four_half_or, r1_orc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2267

namespace Found.Pnp2284

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (cnfv allBits)
open Found.Pnp9 (V pow2)
open Found.Pnp11 (full)
open Found.Pnp2228 (cnt PwNe)
open Found.Pnp2231 (accS)
open Found.Pnp2240 (Wb)
open Found.Pnp2241 (famL)
open Found.Pnp2243 (sgnI posI)
open Found.Pnp2244 (MP evM DegLe)
open Found.Pnp2245 (clQ)
open Found.Pnp2248 (usgn upos)
open Found.Pnp2250 (fullU)
open Found.Pnp2252 (Complete eqR)
open Found.Pnp2253 (scr)
open Found.Pnp2255 (btCs)
open Found.Pnp2256 (ocnt orc_no)
open Found.Pnp2239 (tsum tsum_mono_len tsum_mul_r tsum_const)
open Found.Pnp2257 (blk nb and3 tsum_eq_len)
open Found.Pnp2259 (decV nbits)
open Found.Pnp2260 (decP dec_exact)
open Found.Pnp2264 (tkR drR tkR_app drR_app tsum_split)
open Found.Pnp2265 (flatA and3_flat count_sumN)
open Found.Pnp2266 (gap1 gap2 gap3 pw_add pow2_nbits)
open Found.Pnp2267 (oA one_le_pow2f)

variable {R : Type}

/-- Three oracle blocks on the first N3 points, the fourth test on the rest. -/
def flat4 (N3 : Nat) (T4 : List R -> Bool) (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool)
    (v : List R) : Bool :=
  flatA F m1 m2 m3 A1 A2 A3 (tkR N3 v) && T4 (drR N3 v)

theorem cnt_and_r (a b : Bool) : cnt (a && b) <= cnt b := by
  cases a <;> cases b <;> decide

theorem and_sum_l (els : List R) (N3 N4 : Nat) (a b : List R -> Bool) :
    tsum els N3 (fun u => tsum els N4 (fun v => cnt (a u && b v))) <=
      tsum els N3 (fun u => cnt (a u)) * els.length ^ N4 := by
  rw [tsum_mul_r]
  refine tsum_mono_len els N3 _ _ (fun u _ => ?_)
  cases a u with
  | false =>
    show tsum els N4 (fun _ => 0) <= 0 * els.length ^ N4
    rw [tsum_const, Nat.mul_zero, Nat.zero_mul]
    exact Nat.le_refl 0
  | true =>
    show tsum els N4 (fun v => cnt (b v)) <= 1 * els.length ^ N4
    refine Nat.le_trans (tsum_mono_len els N4 _ (fun _ => 1) (fun v _ => Found.Pnp2228.cnt_le (b v))) ?_
    rw [tsum_const, Nat.mul_one, Nat.one_mul]
    exact Nat.le_refl _

theorem and_sum_r (els : List R) (N3 N4 : Nat) (a b : List R -> Bool) :
    tsum els N3 (fun u => tsum els N4 (fun v => cnt (a u && b v))) <=
      els.length ^ N3 * tsum els N4 (fun v => cnt (b v)) := by
  rw [<- tsum_const els (tsum els N4 (fun v => cnt (b v))) N3]
  exact tsum_mono_len els N3 _ _ (fun u _ => tsum_mono_len els N4 _ _ (fun v _ => cnt_and_r (a u) (b v)))

/-- **Four blocks, no instance.** If one of the three oracle bounds holds or the fourth test rejects half of its
    points, the decoded four-block test accepts at most half of the random bit strings. -/
theorem four_half_or (K : CRing R) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (d : R)
    (els : List R) (hc : Complete els) (hp : PwNe els) (f : Nat) (hl : els.length = 2 ^ f)
    (F m1 m2 m3 : Nat) (A1 A2 A3 : List R -> List R -> List R -> Bool) (b1 b2 b3 : Nat) (N4 : Nat)
    (T4 : List R -> Bool)
    (hdich : (blk els m1 F (fun b r h => cnt (A1 b r h)) * els.length <= b1 \/
      blk els m2 F (fun b r h => cnt (A2 b r h)) * els.length <= b2 \/
      blk els m3 F (fun b r h => cnt (A3 b r h)) * els.length <= b3) \/
      2 * tsum els N4 (fun v => cnt (T4 v)) <= els.length ^ N4)
    (c1 : 2 * b1 <= els.length * nb els m1 F) (c2 : 2 * b2 <= els.length * nb els m2 F)
    (c3 : 2 * b3 <= els.length * nb els m3 F) :
    2 * Found.Owf1.count (fun w => flat4 (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) T4 F m1 m2 m3 A1 A2 A3
        (decV (decP d els) f (N4 + (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))) w))
      (allBits (nbits f (N4 + (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))))) <=
      pow2 (nbits f (N4 + (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))))) := by
  have he : 1 <= els.length := by rw [hl]; exact one_le_pow2f f
  have hc4 := dec_exact K deq hdeq d els hc hp f hl (N4 + (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))))
    (fun v => cnt (flat4 (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) T4 F m1 m2 m3 A1 A2 A3 v))
  rw [<- count_sumN] at hc4
  have hs : tsum els (N4 + (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))))
      (fun v => cnt (flat4 (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) T4 F m1 m2 m3 A1 A2 A3 v)) =
      tsum els (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))
        (fun u => tsum els N4 (fun v => cnt (flatA F m1 m2 m3 A1 A2 A3 u && T4 v))) := by
    rw [tsum_split els N4]
    exact tsum_eq_len els _ _ _ (fun u hu => tsum_eq_len els N4 _ _ (fun v _ => by
      have e1 : tkR (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) (u ++ v) = u := by
        rw [<- hu]; exact tkR_app v u
      have e2 : drR (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) (u ++ v) = v := by
        rw [<- hu]; exact drR_app v u
      show cnt (flatA F m1 m2 m3 A1 A2 A3 (tkR (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) (u ++ v)) &&
        T4 (drR (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) (u ++ v))) = _
      rw [e1, e2]))
  rw [hs] at hc4
  rw [pow2_nbits, <- hl, pw_add]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) hc4) ?_
  cases hdich with
  | inl horc =>
    have h3 : 2 * and3 els F m1 m2 m3 A1 A2 A3 <=
        els.length ^ (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) := by
      cases horc with
      | inl h => exact gap1 els he F m1 m2 m3 A1 A2 A3 b1 h c1
      | inr h =>
        cases h with
        | inl h => exact gap2 els he F m1 m2 m3 A1 A2 A3 b2 h c2
        | inr h => exact gap3 els he F m1 m2 m3 A1 A2 A3 b3 h c3
    rw [and3_flat] at h3
    have hl2 := and_sum_l els (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) N4
      (flatA F m1 m2 m3 A1 A2 A3) T4
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) hl2) ?_
    have e : 2 * (tsum els (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))
        (fun u => cnt (flatA F m1 m2 m3 A1 A2 A3 u)) * els.length ^ N4) =
        els.length ^ N4 * (2 * tsum els (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))
          (fun u => cnt (flatA F m1 m2 m3 A1 A2 A3 u))) := by
      generalize tsum els (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1)))
        (fun u => cnt (flatA F m1 m2 m3 A1 A2 A3 u)) = x
      generalize els.length ^ N4 = y
      lib_nat
    rw [e]
    exact Nat.mul_le_mul (Nat.le_refl _) h3
  | inr h4 =>
    have hr2 := and_sum_r els (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) N4
      (flatA F m1 m2 m3 A1 A2 A3) T4
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) hr2) ?_
    have e : 2 * (els.length ^ (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) * tsum els N4 (fun v => cnt (T4 v))) =
        (2 * tsum els N4 (fun v => cnt (T4 v))) * els.length ^ (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) := by
      generalize tsum els N4 (fun v => cnt (T4 v)) = x
      generalize els.length ^ (((F + m3) + m3) + (((F + m2) + m2) + ((F + m1) + m1))) = y
      lib_nat
    rw [e]
    exact Nat.mul_le_mul h4 (Nat.le_refl _)

/-- **R1.** The no-instance side with the fourth block: window 4's dichotomy hdich (low_dich after the bridges)
    gives at most half of the random bit strings for the decoded four-block verifier. -/
theorem r1_orc (K : CRing R) (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els) (hpw : PwNe els)
    (delta : List Bool -> Nat -> Bool) (LT LW LK LU k W T d : Nat)
    (hT : T <= 2 ^ LT) (hW : W <= 2 ^ LW) (hk : k <= 2 ^ LK) (ps : List (Nat × (Nat × Bool)))
    (hLU : (fullU k W T ps).length <= 2 ^ LU)
    (hno : forall s : V -> Bool, cnfv s (full delta k W T ps) = true -> False)
    (O : List R -> R) (B : Nat) (N4 : Nat) (T4 : List R -> Bool)
    (hdich : (exists P : MP R (LT + (LW + LK)), DegLe (R := R) d (LT + (LW + LK)) P /\
      tsum els (LT + (LW + LK)) (fun x => cnt (!(eqR K deq (O x) (evM K (LT + (LW + LK)) P x)))) <= B) \/
      2 * tsum els N4 (fun v => cnt (T4 v)) <= els.length ^ N4)
    (ts : List R) (hdt : Dist ts) (hlt : ts.length = (LT + (LW + LK)) * (d + 1) + 1)
    (hts : forall t, t ∈ ts -> K.mul (inv t) t = K.one)
    (Pw Pb Pu : List R -> List R -> List R)
    (dd : R) (f : Nat) (hl : els.length = 2 ^ f)
    (c1 : 2 * (((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) * (els.length ^ (LT + (LW + LK)) * els.length ^ (LT + (LW + LK))) * els.length ^ (LT + (LW + LK)) + els.length ^ (LT + (LW + LK)) * (els.length ^ (LT + (LW + LK)) * (2 * (ts.length * B))) * els.length) <= els.length * nb els (LT + (LW + LK)) (LT + (LW + LK)))
    (c2 : 2 * (((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) * els.length ^ (LT + (LW + LK) + (k + (k + k)))) * els.length ^ (LT + (LW + LK)) + els.length ^ (LT + (LW + LK) + (k + (k + k))) * (els.length ^ (LT + (LW + LK) + (k + (k + k))) * ((famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)).length * (ts.length * B))) * els.length) <= els.length * nb els (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)))
    (c3 : 2 * ((LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU) * (els.length ^ LU * els.length ^ LU) * els.length ^ (LT + (LW + LK)) + els.length ^ LU * (els.length ^ LU * ((famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1).length * (ts.length * B))) * els.length) <= els.length * nb els LU (LT + (LW + LK))) :
    2 * Found.Owf1.count (fun w => flat4 ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK))))) T4 (LT + (LW + LK)) (LT + (LW + LK)) (LT + (LW + LK) + (k + (k + k))) LU (oA K deq inv O ts (1 + (d + d)) (LT + (LW + LK)) (btCs K (LT + (LW + LK))) Pb) (oA K deq inv O ts (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k))) (famL K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T) (k + (k + k) + 1)) Pw) (oA K deq inv O ts (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU (famL K LU (LT + (LW + LK)) (usgn (fullU k W T ps)) (upos LT LW LK (fullU k W T ps)) 1) Pu)
        (decV (decP dd els) f (N4 + ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK)))))) w))
      (allBits (nbits f (N4 + ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK)))))))) <=
      pow2 (nbits f (N4 + ((((LT + (LW + LK)) + LU) + LU) + ((((LT + (LW + LK)) + (LT + (LW + LK) + (k + (k + k)))) + (LT + (LW + LK) + (k + (k + k)))) + (((LT + (LW + LK)) + (LT + (LW + LK))) + (LT + (LW + LK))))))) := by
  refine four_half_or K deq hdeq dd els hc hpw f hl _ _ _ _ _ _ _ _ _ _ N4 T4 ?_ c1 c2 c3
  cases hdich with
  | inl hl4 =>
    match hl4 with
    | ⟨P, hP, hB⟩ =>
      exact Or.inl (orc_no K hK h10 inv hinv deq hdeq els hc hpw delta LT LW LK LU k W T d hT hW hk ps hLU hno O P hP B hB
        ts hdt hlt hts Pw Pb Pu)
  | inr h4 => exact Or.inr h4

end Found.Pnp2284

#print axioms Found.Pnp2284.flat4
#print axioms Found.Pnp2284.cnt_and_r
#print axioms Found.Pnp2284.and_sum_l
#print axioms Found.Pnp2284.and_sum_r
#print axioms Found.Pnp2284.four_half_or
#print axioms Found.Pnp2284.r1_orc
