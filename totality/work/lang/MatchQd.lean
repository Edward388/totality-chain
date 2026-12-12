/-
  lang/MatchQd — the quadratic character of ℚ(√d) matches its Galois representation (P1g5, P1g6): GalMatch (rhoQd d)
  t with t_p = (1, (d/p)), (d/p) = (a/p) for the residue a of d mod p, exceptional set S = {0, …, 2|d| + 2}.
  For p ∉ S, p is odd and p ∤ 2d; Euler's criterion (QRChain.euler_pm, euler_iff) gives a^h ≡ 1 exactly when
  (a/p) = 1 and a^h ≡ −1 otherwise, so id (resp. conj) is a Frobenius element at every 𝔓 | p (QdFrob), the other is
  not (QdFrob.frob_uniq), and a prime above p exists because y² − d is squarefree mod p (2d invertible by Fermat).
    redP, tQd                 a = d mod p; t_p = (1, (a/p), 0, …)
    upto, mem_upto, gt_of_not_mem, mem1    S = {0, …, N}; p ∉ S ⇒ N < p
    natAbs_neg, natAbs_mul, natAbs2, abs0, dbl0, ndvd    p > |x| ≥ 1 ⇒ p ∤ x
    oddf                      a prime p ≠ 2 is 2g + 3
    finish                    Unram and HasFrobPoly from one Frobenius element that is the only one
    core, match_v, match_qd   the matching at p ∉ S; GalMatch
  Lean 4 core plus lang/QdFrob, lang/RhoQd, lang/IrrEx, lang/MatchC; proofs by hand, no axioms.
-/
import lang.QdFrob
import lang.RhoQd
import lang.IrrEx
import lang.MatchC

namespace MatchQd

open NumField GalFin GalRep SatakeT LGLGal FTAChain QRChain QdNF QdAut QdEuler QdFrob RhoQd RhoI CycChi

/-- the residue of d mod p (p ≥ 2). -/
def redP (d : Int) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | m + 2 => IrrEx.redI m d

/-- t_p = (1, (d/p), 0, …). -/
def tQd (d : Int) (p : Nat) : Nat → Int
  | 0 => 1
  | 1 => chiQ p (redP d p)
  | _ + 2 => 0

/-- [n, n − 1, …, 0]. -/
def upto : Nat → List Nat
  | 0 => [0]
  | n + 1 => (n + 1) :: upto n

theorem mem_upto : ∀ n k : Nat, k ≤ n → k ∈ upto n
  | 0, 0, _ => List.Mem.head _
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k, h => match Nat.eq_or_lt_of_le h with
    | Or.inl e => by rw [e]; exact List.Mem.head _
    | Or.inr l => List.Mem.tail _ (mem_upto n k (Nat.le_of_lt_succ l))

theorem gt_of_not_mem (n p : Nat) (h : p ∈ upto n → False) : n < p :=
  match Nat.lt_or_ge n p with
  | Or.inl l => l
  | Or.inr g => (h (mem_upto n p g)).elim

theorem mem1 {a b : Nat} (h : a ∈ [b]) : a = b := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

theorem natAbs_neg : ∀ n : Nat, (Int.negOfNat n).natAbs = n
  | 0 => rfl
  | _ + 1 => rfl

theorem natAbs_mul (p : Nat) : ∀ t : Int, (Int.ofNat p * t).natAbs = p * t.natAbs
  | Int.ofNat _ => rfl
  | Int.negSucc k => natAbs_neg (p * (k + 1))

theorem natAbs2 (d : Int) : (2 * d).natAbs = 2 * d.natAbs := natAbs_mul 2 d

theorem abs0 (d : Int) (hd : ∀ r : Int, r * r = d → False) : d.natAbs = 0 → False :=
  match d, hd with
  | Int.ofNat 0, hd => fun _ => hd 0 rfl
  | Int.ofNat (_ + 1), _ => fun e => Nat.noConfusion e
  | Int.negSucc _, _ => fun e => Nat.noConfusion e

theorem dbl0 : ∀ n : Nat, 2 * n = 0 → n = 0
  | 0, _ => rfl
  | n + 1, e => by
    have e2 : (2 * n + 1) + 1 = 0 := (by lib_nat : (2 * n + 1) + 1 = 2 * (n + 1)).trans e
    exact Nat.noConfusion e2

/-- **p > |x| ≥ 1 ⇒ p ∤ x**. -/
theorem ndvd (x : Int) (p : Nat) (hx : x.natAbs = 0 → False) (hp : x.natAbs < p) (t : Int)
    (h : x = Int.ofNat p * t) : False :=
  have e : x.natAbs = p * t.natAbs := (congrArg Int.natAbs h).trans (natAbs_mul p t)
  match t.natAbs, e with
  | 0, e => hx e
  | k + 1, e => Nat.lt_irrefl p (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left p (p * k)) (Nat.le_of_eq e.symm)) hp)

/-- a prime p ≠ 2 is 2g + 3. -/
theorem oddf (p : Nat) (hp : PrimeN p) (hne : p ∈ [2] → False) :
    Exists fun g : Nat => p = g + 1 + (g + 1) + 1 :=
  match MatchI.mod4 p hp hne with
  | Or.inl ⟨k, hk⟩ => ⟨2 * k + 1, hk.trans (by lib_nat)⟩
  | Or.inr ⟨k, hk⟩ => ⟨2 * k, hk.trans (by lib_nat)⟩

section
variable (d : Int) (hd : ∀ r : Int, r * r = d → False)

/-- **Unram and HasFrobPoly** from a Frobenius element σ_(a0) at every 𝔓 | v that is the only one. -/
theorem finish (ℓ : Nat) (v : Place NFQ.nfQ) (x : Int) (a0 : Nat) (ha0 : a0 < 2) (hx : rhoI a0 = [[x]])
    (hex : Exists fun P : Place (nfD d hd) => P.p = v.p)
    (hF : ∀ Pa : PrimeAbove NFQ.nfQ (nfD d hd) (embQD d hd) v, Frob Pa ((galD d hd).G.get ⟨a0, ha0⟩))
    (hU : ∀ Pa : PrimeAbove NFQ.nfQ (nfD d hd) (embQD d hd) v, ∀ a : Nat, ∀ ha : a < 2,
      Frob Pa ((galD d hd).G.get ⟨a, ha⟩) → a = a0)
    (hchi : tQd d v.p 1 = x) :
    Unram (rhoQd d hd ℓ) v ∧ HasFrobPoly (rhoQd d hd ℓ) v (heckeChar 1 (normP v) (tQd d v.p)) :=
  ⟨⟨fun _ => match hex with
      | ⟨P, hP⟩ => ⟨⟨P, hP, PlaceQ.over_any v P.g⟩, trivial⟩,
    fun _ Pa => ⟨a0, ha0, hF Pa⟩⟩,
   fun _ Pa a ha hF' => by
    have e := hU Pa a ha hF'
    show PEqMod _ (charPoly 1 (rhoI a)) _
    rw [e, hx]
    exact MatchC.frob_poly _ _ _ x hchi rfl⟩

theorem core (ℓ : Nat) (v : Place NFQ.nfQ) (g : Nat)
    (hg : v.p = g + 1 + (g + 1) + 1) (hm : v.p = g + 1 + g + 1 + 1) (hpm : PrimeN (g + 1 + g + 1 + 1))
    (h2d : ∀ t : Int, 2 * d = Int.ofNat v.p * t → False) :
    Unram (rhoQd d hd ℓ) v ∧ HasFrobPoly (rhoQd d hd ℓ) v (heckeChar 1 (normP v) (tQd d v.p)) :=
  have hP : Pr (g + 1 + g + 1 + 1) := ⟨⟨g + 1 + g, rfl⟩, SplitI.hpr_of _ hpm⟩
  have hn : ∀ t : Int, d = (Int.ofNat (g + 1 + g + 1 + 1)) * t → False := fun t e => h2d (2 * t) (by rw [hm, e]; lib_int)
  have hn2 : ∀ t : Int, 2 * d = (Int.ofNat (g + 1 + g + 1 + 1)) * t → False := fun t e => h2d t (by rw [hm]; exact e)
  match IrrEx.redI_spec (g + 1 + g) d, IrrEx.redI_spec (g + 1 + g) (2 * d) with
  | ⟨t0, ht0⟩, ⟨t2, ht2⟩ =>
    have hna : ¬ Dv (g + 1 + g + 1 + 1) (IrrEx.redI (g + 1 + g) d) := fun ⟨k, hk⟩ => hn (t0 + Int.ofNat k) (by
      rw [(by lib_int : d = (d - Int.ofNat (IrrEx.redI (g + 1 + g) d)) + Int.ofNat (IrrEx.redI (g + 1 + g) d)), ht0, hk]
      show (Int.ofNat (g + 1 + g + 1 + 1)) * t0 + Int.ofNat k * (Int.ofNat (g + 1 + g + 1 + 1)) = _
      lib_int)
    have hnb : ¬ Dv (g + 1 + g + 1 + 1) (IrrEx.redI (g + 1 + g) (2 * d)) := fun ⟨k, hk⟩ => hn2 (t2 + Int.ofNat k) (by
      rw [(by lib_int : 2 * d = (2 * d - Int.ofNat (IrrEx.redI (g + 1 + g) (2 * d))) + Int.ofNat (IrrEx.redI (g + 1 + g) (2 * d))), ht2, hk]
      show (Int.ofNat (g + 1 + g + 1 + 1)) * t2 + Int.ofNat k * (Int.ofNat (g + 1 + g + 1 + 1)) = _
      lib_int)
    match fermat_nat (g + 1 + g) hpm (IrrEx.redI (g + 1 + g) (2 * d)) hnb, ipw_cong (Int.ofNat (g + 1 + g + 1 + 1)) d _ t0 ht0 (g + 1) with
    | ⟨q2, hq2⟩, ⟨s, hs⟩ =>
      have e1 : Int.ofNat ((IrrEx.redI (g + 1 + g) (2 * d)) ^ (g + 1 + g)) * Int.ofNat (IrrEx.redI (g + 1 + g) (2 * d)) = 1 + (Int.ofNat (g + 1 + g + 1 + 1)) * Int.ofNat q2 :=
        congrArg Int.ofNat hq2
      have hsq : SqfreeMod v.p (fD d) := sqf_d d v.p (Int.ofNat ((IrrEx.redI (g + 1 + g) (2 * d)) ^ (g + 1 + g)))
        (t2 * Int.ofNat ((IrrEx.redI (g + 1 + g) (2 * d)) ^ (g + 1 + g)) + Int.ofNat q2) (by
          rw [hm, (by lib_int : 2 * d * Int.ofNat ((IrrEx.redI (g + 1 + g) (2 * d)) ^ (g + 1 + g))
            = (2 * d - Int.ofNat (IrrEx.redI (g + 1 + g) (2 * d))) * Int.ofNat ((IrrEx.redI (g + 1 + g) (2 * d)) ^ (g + 1 + g))
              + Int.ofNat ((IrrEx.redI (g + 1 + g) (2 * d)) ^ (g + 1 + g)) * Int.ofNat (IrrEx.redI (g + 1 + g) (2 * d))), ht2, e1]
          lib_int)
      have hex : Exists fun P : Place (nfD d hd) => P.p = v.p := IrrEx.place_ex (nfD d hd) v.p v.prime hsq
      match rem_spec (g + 1 + g + 1) ((IrrEx.redI (g + 1 + g) d) ^ (g + 1)) with
      | ⟨q, r, _, hq, _, hr⟩ =>
        match hb : legB (g + 1 + g + 1 + 1) (IrrEx.redI (g + 1 + g) d) with
        | true =>
          have e : rem (g + 1 + g + 1 + 1) ((IrrEx.redI (g + 1 + g) d) ^ (g + 1)) = 1 :=
            (euler_iff (g + 1) (IrrEx.redI (g + 1 + g) d) hP hna).mpr ((legB_iff (g + 1 + g + 1) (IrrEx.redI (g + 1 + g) d)).mp hb)
          have hr1 : r = 1 := hr.symm.trans e
          have ea : ipw (Int.ofNat (IrrEx.redI (g + 1 + g) d)) (g + 1) = Int.ofNat q * (Int.ofNat (g + 1 + g + 1 + 1)) + 1 := by
            (rw [← ipw_nat, hq, hr1]) <;> rfl
          have hid : ∀ Pa : PrimeAbove NFQ.nfQ (nfD d hd) (embQD d hd) v, Frob Pa (idD d hd) := fun Pa =>
            frob_id d hd v Pa (g + 1) hg (s + Int.ofNat q) (by
              rw [hm, (by lib_int : ipw d (g + 1) - 1 = (ipw d (g + 1) - ipw (Int.ofNat (IrrEx.redI (g + 1 + g) d)) (g + 1))
                + (ipw (Int.ofNat (IrrEx.redI (g + 1 + g) d)) (g + 1) - 1)), hs, ea]
              lib_int)
          finish d hd ℓ v 1 0 (Nat.zero_lt_succ 1) rfl hex hid
            (fun Pa a ha hF => match a, ha, hF with
              | 0, _, _ => rfl
              | 1, _, hF => (frob_uniq d hd v Pa h2d (hid Pa) hF).elim
              | a + 2, ha, _ => absurd ha (lt2 a))
            (by
              show chiQ v.p (redP d v.p) = 1
              rw [hm]
              show bchi (legB (g + 1 + g + 1 + 1) (IrrEx.redI (g + 1 + g) d)) = 1
              rw [hb]
              rfl)
        | false =>
          match euler_pm (g + 1) (IrrEx.redI (g + 1 + g) d) hP hna with
          | Or.inl e => Bool.noConfusion (hb.symm.trans
              ((legB_iff (g + 1 + g + 1) (IrrEx.redI (g + 1 + g) d)).mpr ((euler_iff (g + 1) (IrrEx.redI (g + 1 + g) d) hP hna).mp e)))
          | Or.inr e =>
            have hr2 : r = g + 1 + (g + 1) := hr.symm.trans e
            have ea : ipw (Int.ofNat (IrrEx.redI (g + 1 + g) d)) (g + 1) + 1 = Int.ofNat (q + 1) * (Int.ofNat (g + 1 + g + 1 + 1)) := by
              (rw [← ipw_nat, hq, hr2]) <;>
              exact congrArg Int.ofNat (by lib_nat : q * (g + 1 + g + 1 + 1) + (g + 1 + (g + 1)) + 1 = (q + 1) * (g + 1 + g + 1 + 1))
            have hcj : ∀ Pa : PrimeAbove NFQ.nfQ (nfD d hd) (embQD d hd) v, Frob Pa (conjD d hd) := fun Pa =>
              frob_conj d hd v Pa (g + 1) hg (s + Int.ofNat (q + 1)) (by
                rw [hm, (by lib_int : ipw d (g + 1) + 1 = (ipw d (g + 1) - ipw (Int.ofNat (IrrEx.redI (g + 1 + g) d)) (g + 1))
                  + (ipw (Int.ofNat (IrrEx.redI (g + 1 + g) d)) (g + 1) + 1)), hs, ea]
                lib_int)
            finish d hd ℓ v (-1) 1 (Nat.lt_succ_self 1) rfl hex hcj
              (fun Pa a ha hF => match a, ha, hF with
                | 0, _, hF => (frob_uniq d hd v Pa h2d hF (hcj Pa)).elim
                | 1, _, _ => rfl
                | a + 2, ha, _ => absurd ha (lt2 a))
              (by
                show chiQ v.p (redP d v.p) = -1
                rw [hm]
                show bchi (legB (g + 1 + g + 1 + 1) (IrrEx.redI (g + 1 + g) d)) = -1
                rw [hb]
                rfl)

/-- **Unram and HasFrobPoly at every p ∉ {0, …, 2|d| + 2}**. -/
theorem match_v (ℓ : Nat) (v : Place NFQ.nfQ) (hne : v.p ∈ upto (2 * d.natAbs + 2) → False) :
    Unram (rhoQd d hd ℓ) v ∧ HasFrobPoly (rhoQd d hd ℓ) v (heckeChar 1 (normP v) (tQd d v.p)) :=
  have hlt : 2 * d.natAbs + 2 < v.p := gt_of_not_mem _ _ hne
  have hne2 : v.p ∈ [2] → False := fun h =>
    hne (by rw [mem1 h]; exact mem_upto _ 2 (Nat.le_add_left 2 _))
  have h2d : ∀ t : Int, 2 * d = Int.ofNat v.p * t → False := fun t h =>
    ndvd (2 * d) v.p (fun e => abs0 d hd (dbl0 _ ((natAbs2 d).symm.trans e)))
      (by rw [natAbs2]; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hlt) t h
  match oddf v.p v.prime hne2 with
  | ⟨g, hg⟩ =>
    have hm : v.p = g + 1 + g + 1 + 1 := hg.trans (by lib_nat)
    have hpm : PrimeN (g + 1 + g + 1 + 1) := by rw [← hm]; exact v.prime
    core d hd ℓ v g hg hm hpm h2d

/-- **the quadratic character of ℚ(√d) matches ρ away from {0, …, 2|d| + 2}**. -/
theorem match_qd (ℓ : Nat) : GalMatch (rhoQd d hd ℓ) (fun v i => tQd d v.p i) :=
  ⟨upto (2 * d.natAbs + 2), fun v hne => match_v d hd ℓ v hne⟩

end

end MatchQd

#print axioms MatchQd.redP
#print axioms MatchQd.tQd
#print axioms MatchQd.upto
#print axioms MatchQd.mem_upto
#print axioms MatchQd.gt_of_not_mem
#print axioms MatchQd.mem1
#print axioms MatchQd.natAbs_neg
#print axioms MatchQd.natAbs_mul
#print axioms MatchQd.natAbs2
#print axioms MatchQd.abs0
#print axioms MatchQd.dbl0
#print axioms MatchQd.ndvd
#print axioms MatchQd.oddf
#print axioms MatchQd.finish
#print axioms MatchQd.core
#print axioms MatchQd.match_v
#print axioms MatchQd.match_qd
