/-
  ns/GoodNext.lean — T37 (goal G859c2-s3c): good steps (enstrophy ≤ b) occur after every step within L steps, for
  arbitrary data and uniformly in the truncation, and the window chain over good starts with the enstrophy test as
  the good-step predicate.
    good_next      if L·hν·b > E_0 + hν·Z_0, then after every m there is m' ∈ (m, m + L] with Z_{m'} ≤ b
                   (ns/GoodStep.good_step on the horizon m + L)
    good_chain_z   if the window step d_{m'} ≤ c·d_m + σ holds between good steps m < m' ≤ m + L, then from a good
                   m₀, for every K some good s ∈ [m₀ + K, m₀ + K·L] has d_s ≤ c^K d_{m₀} + σ·Σ_{j<K} c^j
  The window-step hypothesis between good steps is the remaining (main-problem) condition.
  Lean 4 core plus ns/GoodStep, ns/GoodChain.
-/
import ns.GoodStep
import ns.GoodChain

namespace GoodNext
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin CFLStep CFLGlobal EventSmall BadCount BadRun
  GoodStep EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **A good step after every step, within L steps.** -/
theorem good_next (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es)
    (b : R) (L : Nat)
    (hL : ¬ Le K O.toCone (K.mul (castN K L) (K.mul (K.mul h ν) b))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))))
    (m : Nat) :
    ∃ m', m < m' ∧ m' ≤ m + L ∧
      Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a m' r) (a m' r))) l) b := by
  obtain ⟨t, ht, hb⟩ := good_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0
    (m + L) b m L (Nat.le_succ _) hL
  exact ⟨m + t + 1, Nat.lt_succ_of_le (Nat.le_add_right m t), Nat.succ_le_of_lt (Nat.add_lt_add_left ht m), hb⟩

include mul_inv h10 in
/-- **The window chain over good starts, goodness = enstrophy ≤ b.** -/
theorem good_chain_z (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es)
    (b : R) (L : Nat)
    (hL : ¬ Le K O.toCone (K.mul (castN K L) (K.mul (K.mul h ν) b))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))))
    (d : Nat → R) (c σ : R) (hc : O.nn c)
    (hwin : ∀ m m', m < m' → m' ≤ m + L →
      Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a m r) (a m r))) l) b →
      Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a m' r) (a m' r))) l) b →
      Le K O.toCone (d m') (K.add (K.mul c (d m)) σ))
    (m0 : Nat) (g0 : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a m0 r) (a m0 r))) l) b) :
    ∀ K' : Nat, ∃ s, m0 + K' ≤ s ∧ s ≤ m0 + K' * L ∧
      Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a s r) (a s r))) l) b ∧
      Le K O.toCone (d s) (K.add (K.mul (pwr K c K') (d m0)) (K.mul σ (sumN K (pwr K c) K'))) :=
  GoodChain.good_chain K O (fun m => Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a m r) (a m r))) l) b)
    d c σ L hc (fun m gm => by
      obtain ⟨m', h1', h2', g'⟩ := good_next K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP
        hcfl h0 b L hL m
      exact ⟨m', h1', h2', g', hwin m m' h1' h2' gm g'⟩) m0 g0

end Gen

end GoodNext

#print axioms GoodNext.good_next
#print axioms GoodNext.good_chain_z
