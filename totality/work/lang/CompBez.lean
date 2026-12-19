/-
  lang/CompBez — the Bezout identity moves from θ to nearby elements (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward
  Tower.galois). Over any commutative ring a polynomial changes by a multiple of m when its argument does:
      p (x + m y) = p (x) + m z   for some z                                                       (ev_near)
  In Q = ℤ[y]/(G) an element b whose coordinates are those of θ plus M k is b = θ + ι(M) · Σ_s ι(k_s) θ^s
  (ssum_ext, ssum_lin, b_eq, from lang/MulMat.expand). With M = L^δ · L^δ · L the Bezout identity of
  lang/WRootSeq at θ therefore holds at b with a new error term (bez_near), and lang/CompSeq.near_seq gives a root
  sequence of G in its layer starting at b from the Bezout identity at θ alone (seq_of_theta).
    ev_near, alg, ssum_ext, ssum_lin, b_eq, bez_near, seq_of_theta
  Lean 4 core plus lang/CompSeq; proofs by hand (lib_ring), no axioms.
-/
import lang.CompSeq
import lib.RingTac

namespace CompBez

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open LocDich (intZT)
open MulMat (Ssum coord expand)

section
variable {R : Type} (K : CRing R)

/-- **a polynomial moves by a multiple of m when its argument does.** -/
theorem ev_near (x y m : R) : ∀ p : List R,
    Exists fun z : R => ev K p (K.add x (K.mul m y)) = K.add (ev K p x) (K.mul m z)
  | [] => ⟨K.zero, by
      show K.zero = K.add K.zero (K.mul m K.zero)
      lib_ring⟩
  | c :: p => by
    obtain ⟨z, hz⟩ := ev_near x y m p
    refine ⟨K.add (K.mul y (ev K p x)) (K.add (K.mul x z) (K.mul m (K.mul y z))), ?_⟩
    show K.add c (K.mul (K.add x (K.mul m y)) (ev K p (K.add x (K.mul m y))))
      = K.add (K.add c (K.mul x (ev K p x))) (K.mul m (K.add (K.mul y (ev K p x)) (K.add (K.mul x z) (K.mul m (K.mul y z)))))
    rw [hz]
    lib_ring

/-- the algebra of bez_near. -/
theorem alg (A B u1 u2 z1 z2 c l w0 E1 : R)
    (hb : K.add (K.mul A u1) (K.mul B u2) = K.add (K.mul c w0) (K.mul (K.mul c (K.mul K.one (K.mul c l))) E1)) :
    K.add (K.mul A (K.add u1 (K.mul (K.mul c (K.mul c l)) z1))) (K.mul B (K.add u2 (K.mul (K.mul c (K.mul c l)) z2)))
      = K.add (K.mul c w0) (K.mul (K.mul c (K.mul K.one (K.mul c l))) (K.add E1 (K.add (K.mul A z1) (K.mul B z2)))) := by
  have e4 : K.add (K.mul A (K.add u1 (K.mul (K.mul c (K.mul c l)) z1))) (K.mul B (K.add u2 (K.mul (K.mul c (K.mul c l)) z2)))
      = K.add (K.add (K.mul A u1) (K.mul B u2)) (K.mul (K.mul c (K.mul K.one (K.mul c l))) (K.add (K.mul A z1) (K.mul B z2))) := by
    lib_ring
  rw [e4, hb]
  lib_ring

end

section
variable (g : List Int)

theorem ssum_ext : ∀ (t : Nat) (f f' : Nat → Int), (∀ s, f s = f' s) → Ssum intR intZT g t f = Ssum intR intZT g t f'
  | 0, _, _, _ => rfl
  | t + 1, f, f', h => by
    show (qRing intR intZT g).add ((iota intR intZT g).f (f 0))
        ((qRing intR intZT g).mul (theta intR intZT g) (Ssum intR intZT g t (fun s => f (s + 1))))
      = (qRing intR intZT g).add ((iota intR intZT g).f (f' 0))
        ((qRing intR intZT g).mul (theta intR intZT g) (Ssum intR intZT g t (fun s => f' (s + 1))))
    rw [h 0, ssum_ext t (fun s => f (s + 1)) (fun s => f' (s + 1)) (fun s => h (s + 1))]

theorem ssum_lin (M : Int) : ∀ (t : Nat) (f k : Nat → Int),
    Ssum intR intZT g t (fun s => f s + M * k s)
      = (qRing intR intZT g).add (Ssum intR intZT g t f)
          ((qRing intR intZT g).mul ((iota intR intZT g).f M) (Ssum intR intZT g t k))
  | 0, _, _ => by
    show (qRing intR intZT g).zero = (qRing intR intZT g).add (qRing intR intZT g).zero
      ((qRing intR intZT g).mul ((iota intR intZT g).f M) (qRing intR intZT g).zero)
    lib_ring
  | t + 1, f, k => by
    show (qRing intR intZT g).add ((iota intR intZT g).f (f 0 + M * k 0))
        ((qRing intR intZT g).mul (theta intR intZT g) (Ssum intR intZT g t (fun s => f (s + 1) + M * k (s + 1))))
      = (qRing intR intZT g).add
          ((qRing intR intZT g).add ((iota intR intZT g).f (f 0))
            ((qRing intR intZT g).mul (theta intR intZT g) (Ssum intR intZT g t (fun s => f (s + 1)))))
          ((qRing intR intZT g).mul ((iota intR intZT g).f M)
            ((qRing intR intZT g).add ((iota intR intZT g).f (k 0))
              ((qRing intR intZT g).mul (theta intR intZT g) (Ssum intR intZT g t (fun s => k (s + 1))))))
    have e1 : (iota intR intZT g).f (f 0 + M * k 0)
        = (qRing intR intZT g).add ((iota intR intZT g).f (f 0))
            ((qRing intR intZT g).mul ((iota intR intZT g).f M) ((iota intR intZT g).f (k 0))) :=
      ((iota intR intZT g).add _ _).trans (congrArg ((qRing intR intZT g).add _) ((iota intR intZT g).mul _ _))
    rw [e1, ssum_lin M t (fun s => f (s + 1)) (fun s => k (s + 1))]
    lib_ring

/-- **b = θ + ι(M) y** when the coordinates of b are those of θ plus M k. -/
theorem b_eq (M : Int) (b : QT intR intZT g) (k : Nat → Int)
    (hk : ∀ s, coord intR intZT g s b = coord intR intZT g s (theta intR intZT g) + M * k s) :
    b = (qRing intR intZT g).add (theta intR intZT g)
      ((qRing intR intZT g).mul ((iota intR intZT g).f M) (Ssum intR intZT g g.length k)) := by
  have e := ssum_ext g g.length _ _ hk
  rw [expand intR intZT g b, ssum_lin g M, expand intR intZT g (theta intR intZT g)] at e
  exact e

/-- **the Bezout identity at θ holds at b with a new error term.** -/
theorem bez_near (L δ : Nat) (b A B E1 w0 : QT intR intZT g) (k : Nat → Int)
    (hk : ∀ s, coord intR intZT g s b = coord intR intZT g s (theta intR intZT g)
      + Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L) * k s)
    (hb : (qRing intR intZT g).add ((qRing intR intZT g).mul A (ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) (theta intR intZT g))) ((qRing intR intZT g).mul B (ev (qRing intR intZT g) (derivP (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f)) (theta intR intZT g)))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) w0) ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) E1)) :
    Exists fun E1' : QT intR intZT g =>
      (qRing intR intZT g).add ((qRing intR intZT g).mul A (ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) b)) ((qRing intR intZT g).mul B (ev (qRing intR intZT g) (derivP (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f)) b))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) w0) ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) E1') := by
  have hbe := b_eq g _ b k hk
  obtain ⟨z1, h1⟩ := ev_near (qRing intR intZT g) (theta intR intZT g) (Ssum intR intZT g g.length k)
    ((iota intR intZT g).f (Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L))) ((g ++ [intR.one]).map (iota intR intZT g).f)
  obtain ⟨z2, h2⟩ := ev_near (qRing intR intZT g) (theta intR intZT g) (Ssum intR intZT g g.length k)
    ((iota intR intZT g).f (Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L)))
    (derivP (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f))
  refine ⟨(qRing intR intZT g).add E1 ((qRing intR intZT g).add ((qRing intR intZT g).mul A z1) ((qRing intR intZT g).mul B z2)), ?_⟩
  have e2 : (iota intR intZT g).f (Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L))
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))) :=
    ((iota intR intZT g).mul _ _).trans (congrArg ((qRing intR intZT g).mul _) ((iota intR intZT g).mul _ _))
  rw [hbe, h1, h2, e2]
  exact alg (qRing intR intZT g) A B _ _ z1 z2 _ _ w0 E1 hb

/-- **a root sequence of G starting at b from the Bezout identity at θ.** -/
theorem seq_of_theta (L δ : Nat) (n : Nat) (hn : g.length = n + 1) (b A B E1 w0 w' k' : QT intR intZT g)
    (k : Nat → Int)
    (hk : ∀ s, coord intR intZT g s b = coord intR intZT g s (theta intR intZT g)
      + Int.ofNat (L ^ δ) * (Int.ofNat (L ^ δ) * Int.ofNat L) * k s)
    (hb : (qRing intR intZT g).add ((qRing intR intZT g).mul A (ev (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f) (theta intR intZT g))) ((qRing intR intZT g).mul B (ev (qRing intR intZT g) (derivP (qRing intR intZT g) ((g ++ [intR.one]).map (iota intR intZT g).f)) (theta intR intZT g)))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) w0) ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul (qRing intR intZT g).one ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))) E1))
    (hw : (qRing intR intZT g).add ((qRing intR intZT g).mul w' w0) ((qRing intR intZT g).mul k' ((iota intR intZT g).f (Int.ofNat L))) = (qRing intR intZT g).one) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq L (g ++ [intR.one]) (g ++ [intR.one]) r ∧ r 0 = b.1.1 := by
  obtain ⟨E1', hb'⟩ := bez_near g L δ b A B E1 w0 k hk hb
  exact CompSeq.near_seq L δ g n hn b A B E1' w0 w' k' k hk hb' hw

end

end CompBez

#print axioms CompBez.ev_near
#print axioms CompBez.alg
#print axioms CompBez.ssum_ext
#print axioms CompBez.ssum_lin
#print axioms CompBez.b_eq
#print axioms CompBez.bez_near
#print axioms CompBez.seq_of_theta
