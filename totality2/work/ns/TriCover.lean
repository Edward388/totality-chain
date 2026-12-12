/-
  ns/TriCover.lean — T37 (goal G859c2-s3v): the global bound reduces to the explicit window. Every t is ≤ T or of the
  form m + T + 1 (split_le, by hand), so a bound on [0, T] and a bound after T + 1 give a bound for all t (cover); with
  ns/TriExplicit: if Z_t ≤ 3Y on the window [0, T] (T with hν·T·Y ≤ E_0 + β·Z_0 ≤ hν(T + 1)·Y), then Z_t ≤ 3Y for every
  t, uniform in the truncation (window_reduction). What remains for large data is exactly the window [0, T].
    split_le, cover, window_reduction
  Lean 4 core plus ns/TriExplicit.
-/
import ns.TriExplicit

namespace TriCover
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

/-- **Every t is ≤ T or equals m + T + 1, by hand.** -/
theorem split_le (T : Nat) : ∀ t, t ≤ T ∨ ∃ m, t = m + T + 1
  | 0 => Or.inl (Nat.zero_le T)
  | t + 1 => by
    cases split_le T t with
    | inr h =>
      obtain ⟨m, hm⟩ := h
      exact Or.inr ⟨m + 1, by rw [hm, Nat.add_assoc m 1 T, Nat.add_comm 1 T, ← Nat.add_assoc]⟩
    | inl hl =>
      cases hl with
      | refl => exact Or.inr ⟨0, by rw [Nat.zero_add]⟩
      | step h => exact Or.inl (Nat.succ_le_succ h)

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **A bound on [0, T] and after T + 1 is a bound for all t.** -/
theorem cover (Z : Nat → R) (Zm : R) (T : Nat) (hloc : ∀ t, t ≤ T → Le K O.toCone (Z t) Zm)
    (hev : ∀ m, Le K O.toCone (Z (m + T + 1)) Zm) (t : Nat) : Le K O.toCone (Z t) Zm :=
  match split_le T t with
  | Or.inl hl => hloc t hl
  | Or.inr ⟨m, hm⟩ => by rw [hm]; exact hev m

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Global bound from the explicit window: Z_t ≤ 3Y on [0, T] ⇒ Z_t ≤ 3Y for all t.** -/
theorem window_reduction (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) (hκ : O.nn κ)
    (Es Y : R) (hEs : O.nn Es) (hYn : O.nn Y) (hν0 : ν ≠ K.zero)
    (hκν : Le K O.toCone (K.mul κ ν) K.one)
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (u t r)) l = K.zero)
    (hcflE : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Es)
    (T : Nat) (hcT0 : K.mul (K.mul h ν) (castN K (T + 1)) ≠ K.zero)
    (hBY : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l)))
      (K.mul (K.mul (K.mul h ν) (castN K (T + 1))) Y))
    (hq : Le K O.toCone (K.mul (K.mul (K.mul h ν) (castN K T)) Y) (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))))
    (hY : Le K O.toCone (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (TriClose.Cf K ι)) (K.mul (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Y))
      (K.mul (K.mul ν ν) (K.mul ν ν)))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hloc : ∀ t, t ≤ T → Le K O.toCone (TriSum.Zf K l (wt K kz) u t) (K.mul (K.add (K.add K.one K.one) K.one) Y)) :
    ∀ t, Le K O.toCone (TriSum.Zf K l (wt K kz) u t) (K.mul (K.add (K.add K.one K.one) K.one) Y) :=
  cover K O (TriSum.Zf K l (wt K kz) u) _ T hloc
    (TriExplicit.eventual_explicit K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl hκ Es Y hEs hYn hν0 hκν hneut hcflE h0 T hcT0 hBY hq hY hc0)

end Gen

end TriCover

#print axioms TriCover.split_le
#print axioms TriCover.cover
#print axioms TriCover.window_reduction
