/-
  ym/Indep — T45, cycle 43 (Lad2, any finite gauge group, any dimension): integrals of functions of disjoint link
  sets factorize.

  Gauge fields c ∈ cfgs els L (LinkFactor). A function F on fields depends only on the links in a mask S when
  F c = F c' whenever c and c' agree on S.
    getO, agree, depOn          access, agreement on a mask, dependence on a mask
    dep_cons_true/false         a function of g :: c, seen as a function of c
    indep                       F depends on S, H on T, S and T disjoint:
                                  |G|^L · Σ_c F(c) H(c) = (Σ_c F(c)) · (Σ_c H(c))
  (|G| = number of elements, as a ring element; normalised Haar measure: ⟨F H⟩ = ⟨F⟩⟨H⟩.)
  This replaces the ℤ₂ parity split (Factor.even_split) for a general group: link-disjoint parts of a polymer
  integrate independently.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.LinkFactor
import ym.Factor
import ym.Seeds

namespace Indep

open YMChain LinkFactor Closure Factor

variable {R : Type} (K : DetChain.CRing R) {G : Type}

def getO : List G → Nat → Option G
  | [], _ => none
  | g :: _, 0 => some g
  | _ :: c, k + 1 => getO c k

def agree (S : List Bool) (c c' : List G) : Prop := ∀ l, Seeds.nthB S l = true → getO c l = getO c' l

def depOn (S : List Bool) (F : List G → R) : Prop := ∀ c c', agree S c c' → F c = F c'

def natR : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (natR k) K.one

theorem sum_const {A : Type} (x : R) : ∀ l : List A, sumK K (fun _ => x) l = K.mul (natR K l.length) x
  | [] => (DetChain.zero_mul' K x).symm
  | _ :: l => by
    show K.add x (sumK K (fun _ => x) l) = K.mul (K.add (natR K l.length) K.one) x
    rw [sum_const x l, DetChain.right_distrib, K.one_mul, K.add_comm]

def pwN (x : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul x (pwN x k)

theorem dep_tail (s : Bool) (S : List Bool) (F : List G → R) (h : depOn (s :: S) F) (g : G) :
    depOn S (fun c => F (g :: c)) := fun c c' hcc => h (g :: c) (g :: c') (fun l hl => by
  cases l with
  | zero => rfl
  | succ l => exact hcc l hl)

theorem dep_free (S : List Bool) (F : List G → R) (h : depOn (false :: S) F) (g g' : G) (c : List G) :
    F (g :: c) = F (g' :: c) := h _ _ (fun l hl => by
  cases l with
  | zero => exact absurd hl Bool.noConfusion
  | succ l => rfl)

/-- **Independence of functions of disjoint link sets.** -/
theorem indep (els : List G) : ∀ (S T : List Bool) (F H : List G → R), S.length = T.length →
    disjM S T → depOn S F → depOn T H →
    K.mul (pwN K (natR K els.length) S.length) (sumK K (fun c => K.mul (F c) (H c)) (cfgs els S.length))
      = K.mul (sumK K F (cfgs els S.length)) (sumK K H (cfgs els S.length))
  | [], [], F, H, _, _, _, _ => by
    show K.mul K.one (K.add (K.mul (F []) (H [])) K.zero) = K.mul (K.add (F []) K.zero) (K.add (H []) K.zero)
    rw [K.one_mul, DetChain.add_zero', DetChain.add_zero', DetChain.add_zero']
  | [], _ :: _, _, _, h, _, _, _ => absurd h Nat.noConfusion
  | _ :: _, [], _, _, h, _, _, _ => absurd h Nat.noConfusion
  | s :: S, u :: T, F, H, hl, hd, hF, hH => by
    have hl' := Nat.succ.inj hl
    let n := natR K els.length
    -- sums over g :: c
    have split : ∀ Φ : List G → R, sumK K Φ (cfgs els (S.length + 1))
        = sumK K (fun g => sumK K (fun c => Φ (g :: c)) (cfgs els S.length)) els := fun Φ => by
      show sumK K Φ (joinL (els.map (fun g => (cfgs els S.length).map (List.cons g)))) = _
      rw [sumK_join, LinkFactor.sumK_map]
      exact sumK_ext K _ _ (fun g => LinkFactor.sumK_map K Φ _ _) els
    show K.mul (K.mul n (pwN K n S.length)) (sumK K (fun c => K.mul (F c) (H c)) (cfgs els (S.length + 1)))
      = K.mul (sumK K F (cfgs els (S.length + 1))) (sumK K H (cfgs els (S.length + 1)))
    rw [split, split, split]
    cases s with
    | true =>
      -- link 0 is not in T: H does not see it
      have hu : u = false := by
        cases u
        · rfl
        · exact absurd ⟨rfl, rfl⟩ hd.1
      rw [hu] at hH
      cases els with
      | nil =>
        show K.mul (K.mul n _) K.zero = K.mul K.zero K.zero
        rw [DetChain.mul_zero, DetChain.mul_zero]
      | cons g0 rest =>
        let H0 : List G → R := fun c => H (g0 :: c)
        have hHg : ∀ g c, H (g :: c) = H0 c := fun g c => dep_free T H hH g g0 c
        have hH0 : depOn T H0 := dep_tail false T H hH g0
        have e1 : ∀ g, sumK K (fun c => K.mul (F (g :: c)) (H (g :: c))) (cfgs (g0 :: rest) S.length)
            = sumK K (fun c => K.mul (F (g :: c)) (H0 c)) (cfgs (g0 :: rest) S.length) :=
          fun g => sumK_ext K _ _ (fun c => by rw [hHg]) _
        have e2 : sumK K (fun g => sumK K (fun c => H (g :: c)) (cfgs (g0 :: rest) S.length)) (g0 :: rest)
            = K.mul n (sumK K H0 (cfgs (g0 :: rest) S.length)) := by
          rw [sumK_ext K _ _ (fun g => sumK_ext K _ _ (fun c => hHg g c) _), sum_const]
        rw [sumK_ext K _ _ e1, e2, mul_sumK]
        -- Σ_g p n^{|S|} Σ_c F_g H0 = Σ_g (Σ F_g)(Σ H0)
        have e3 : ∀ g, K.mul (K.mul n (pwN K n S.length)) (sumK K (fun c => K.mul (F (g :: c)) (H0 c)) (cfgs (g0 :: rest) S.length))
            = K.mul n (K.mul (sumK K (fun c => F (g :: c)) (cfgs (g0 :: rest) S.length)) (sumK K H0 (cfgs (g0 :: rest) S.length))) := by
          intro g
          rw [K.mul_assoc, indep (g0 :: rest) S T (fun c => F (g :: c)) H0 hl' hd.2 (dep_tail true S F hF g) hH0]
        rw [sumK_ext K _ _ e3, ← mul_sumK, ← sumK_mul]
        rw [K.mul_comm n, K.mul_assoc, K.mul_comm (sumK K H0 _) n]
    | false =>
      cases els with
      | nil =>
        show K.mul (K.mul n _) K.zero = K.mul K.zero K.zero
        rw [DetChain.mul_zero, DetChain.mul_zero]
      | cons g0 rest =>
        let F0 : List G → R := fun c => F (g0 :: c)
        have hFg : ∀ g c, F (g :: c) = F0 c := fun g c => dep_free S F hF g g0 c
        have hF0 : depOn S F0 := dep_tail false S F hF g0
        have e1 : ∀ g, sumK K (fun c => K.mul (F (g :: c)) (H (g :: c))) (cfgs (g0 :: rest) S.length)
            = sumK K (fun c => K.mul (F0 c) (H (g :: c))) (cfgs (g0 :: rest) S.length) :=
          fun g => sumK_ext K _ _ (fun c => by rw [hFg]) _
        have e2 : sumK K (fun g => sumK K (fun c => F (g :: c)) (cfgs (g0 :: rest) S.length)) (g0 :: rest)
            = K.mul n (sumK K F0 (cfgs (g0 :: rest) S.length)) := by
          rw [sumK_ext K _ _ (fun g => sumK_ext K _ _ (fun c => hFg g c) _), sum_const]
        rw [sumK_ext K _ _ e1, e2, mul_sumK]
        have e3 : ∀ g, K.mul (K.mul n (pwN K n S.length)) (sumK K (fun c => K.mul (F0 c) (H (g :: c))) (cfgs (g0 :: rest) S.length))
            = K.mul n (K.mul (sumK K F0 (cfgs (g0 :: rest) S.length)) (sumK K (fun c => H (g :: c)) (cfgs (g0 :: rest) S.length))) := by
          intro g
          rw [K.mul_assoc, indep (g0 :: rest) S T F0 (fun c => H (g :: c)) hl' hd.2 hF0 (dep_tail u T H hH g)]
        rw [sumK_ext K _ _ e3, ← mul_sumK, ← mul_sumK]
        rw [K.mul_assoc]

end Indep

#print axioms Indep.sum_const
#print axioms Indep.indep
