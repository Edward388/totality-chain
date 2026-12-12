/-
  ns/BadCount.lean — T37 (goal G859c2-s1): the discrete form of Leray's structure statement — the number of time
  steps with large enstrophy is bounded by the data, with no dependence on the truncation.
    ind, countB        indicator of a Boolean flag and the number of flagged steps s < n
    le_of_eq''         equality gives ≤
    bad_sum            flagged steps have c ≤ Y_s, all Y_s ≥ 0  ⇒  #flagged·c ≤ Σ_{s<n} Y_s
    bad_count          the same with Σ_{s<n} Y_s ≤ S  ⇒  #flagged·c ≤ S
    count_split        #flagged + #unflagged = n
    diss_total         under the cfl_global hypotheses: Σ_{t ≤ n} hν·Z_{t+1} ≤ E_0 + hν·Z_0
    leray_bad_count    every step t ≤ n flagged only when b ≤ Z_{t+1} satisfies
                       #flagged·(hν·b) ≤ E_0 + hν·Z_0.
  Lean 4 core plus ns/EventSmall.
-/
import ns.EventSmall

namespace BadCount
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin CFLStep CFLGlobal EventSmall

/-- indicator of a Boolean flag -/
def ind : Bool → Nat
  | true => 1
  | false => 0

/-- number of flagged steps among s < n -/
def countB (bad : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countB bad n + ind (bad n)

theorem count_split (bad : Nat → Bool) : ∀ n, countB bad n + countB (fun s => !(bad s)) n = n
  | 0 => rfl
  | n + 1 => by
    have ih := count_split bad n
    show countB bad n + ind (bad n) + (countB (fun s => !(bad s)) n + ind (!(bad n))) = n + 1
    cases bad n with
    | true =>
      show countB bad n + 1 + countB (fun s => !(bad s)) n = n + 1
      rw [Nat.add_right_comm, ih]
    | false =>
      show countB bad n + (countB (fun s => !(bad s)) n + 1) = n + 1
      rw [← Nat.add_assoc, ih]

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem le_of_eq'' (P : Cone K) (x y : R) (e : x = y) : Le K P x y :=
  ⟨K.zero, P.nn_zero, by rw [add_zero' K]; exact e⟩

theorem bad_sum (P : Cone K) (bad : Nat → Bool) (Y : Nat → R) (c : R) (hY : ∀ s, P.nn (Y s)) :
    ∀ n, (∀ s, s < n → bad s = true → Le K P c (Y s)) →
      Le K P (K.mul (castN K (countB bad n)) c) (sumN K Y n)
  | 0, _ => ⟨K.zero, P.nn_zero, by show K.add (K.mul K.zero c) K.zero = K.zero; lib_ring⟩
  | n + 1, h => by
    have ih := bad_sum P bad Y c hY n (fun s hs hb => h s (Nat.lt_succ_of_lt hs) hb)
    show Le K P (K.mul (castN K (countB bad n + ind (bad n))) c) (K.add (sumN K Y n) (Y n))
    cases hb : bad n with
    | true =>
      have s := le_add' K P _ _ _ _ ih (h n (Nat.lt_succ_self n) hb)
      refine le_trans' K P _ _ _ (le_of_eq'' K P _ _ ?_) s
      show K.mul (K.add K.one (castN K (countB bad n))) c = K.add (K.mul (castN K (countB bad n)) c) c
      lib_ring
    | false =>
      have s := le_add' K P _ _ _ _ ih (⟨Y n, hY n, K.zero_add _⟩ : Le K P K.zero (Y n))
      refine le_trans' K P _ _ _ (le_of_eq'' K P _ _ ?_) s
      show K.mul (castN K (countB bad n)) c = K.add (K.mul (castN K (countB bad n)) c) K.zero
      lib_ring

theorem bad_count (P : Cone K) (bad : Nat → Bool) (Y : Nat → R) (c S : R) (hY : ∀ s, P.nn (Y s)) (n : Nat)
    (h : ∀ s, s < n → bad s = true → Le K P c (Y s)) (hS : Le K P (sumN K Y n) S) :
    Le K P (K.mul (castN K (countB bad n)) c) S :=
  le_trans' K P _ _ _ (bad_sum K P bad Y c hY n h) hS

include mul_inv h10 in
/-- the integrated enstrophy over the first n + 1 steps is bounded by the data -/
theorem diss_total (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat) :
    Le K O.toCone
      (sumN K (fun t => K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l)) (n + 1))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have nZ : ∀ t, O.nn (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l) :=
    fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have nE : ∀ t, O.nn (lsum K (fun r => dot3 K (a t r) (a t r)) l) :=
    fun t => lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l
  have nβ : O.nn (beta K M ι h ν Es) := by
    have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nc := cM_nn K O M
    exact O.nn_mul _ _ (O.nn_sq h) (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ (O.nn_sq _) hEs))))
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nc)))
  have g := cfl_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 (n + 1)
  have e1 : Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) (n + 1)))
      (K.add (K.add (lsum K (fun r => dot3 K (a (n + 1) r) (a (n + 1) r)) l)
        (K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) (n + 1))))
        (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (n + 1) r) (a (n + 1) r))) l))) :=
    ⟨K.add (lsum K (fun r => dot3 K (a (n + 1) r) (a (n + 1) r)) l) (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (n + 1) r) (a (n + 1) r))) l)),
      O.nn_add _ _ (nE (n + 1)) (O.nn_mul _ _ nβ (nZ (n + 1))), by lib_ring⟩
  have e2 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l))
    (le_mul_right' K O.toCone hcfl (nZ 0))
  have tot := le_trans' K O.toCone _ _ _ e1 (le_trans' K O.toCone _ _ _ g e2)
  have sm : sumN K (fun t => K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l)) (n + 1)
      = K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) (n + 1)) :=
    NSChain.sumN_mul_left K _ _ (n + 1)
  rw [← sm] at tot
  exact tot

include mul_inv h10 in
/-- Leray's structure statement, discrete: steps with enstrophy at least b are few, uniformly in the truncation -/
theorem leray_bad_count (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat)
    (bad : Nat → Bool) (b : R)
    (hbad : ∀ t, t < n + 1 → bad t = true →
      Le K O.toCone b (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l)) :
    Le K O.toCone (K.mul (castN K (countB bad (n + 1))) (K.mul (K.mul h ν) b))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hY : ∀ t, O.nn (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l)) :=
    fun t => O.nn_mul _ _ (O.nn_mul _ _ hh hν) (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l)
  exact bad_count K O.toCone bad _ _ _ hY (n + 1)
    (fun t ht hb => le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hh hν) (hbad t ht hb))
    (diss_total K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 n)

end Gen

end BadCount

#print axioms BadCount.count_split
#print axioms BadCount.le_of_eq''
#print axioms BadCount.bad_sum
#print axioms BadCount.bad_count
#print axioms BadCount.diss_total
#print axioms BadCount.leray_bad_count
