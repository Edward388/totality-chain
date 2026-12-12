/-
  ns/WindowHyps.lean — T37 (goal G795b-h, piece c): the per-window hypotheses of WindowShift.large_chain from two
  bounds at the window starts. If Q(n·k) ≤ Qmax with Qmax + n·h·c₁Zb² ≤ ν·Zb, and the H² energy at the window start
  is at most Emax, then on the window [n·k, n·k + n]
    window_hyps   Z_{n·k+t} ≤ Zb   and   νA_{n·k+t} + hεB_{n·k+t} ≤ Emax + t·h·D   (t ≤ n),
  which are hZA and hEA of large_chain with E_A = Emax (A = Al, B = Σ w³|u|² definitionally).

  Lean 4 core plus ns/H2LargeLe.
-/
import ns.H2LargeLe

namespace WindowHyps
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale EnstStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **the window hypotheses from Qmax and Emax at the window start** -/
theorem window_hyps (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rc t0 : Nat) (hRM : Rc ≤ Mm + 1)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN0 : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (n k : Nat) (Qmax Emax : R)
    (hQ : Le K O.toCone (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz a) (EnstGalerkin.As K l kz a) (n * k)) Qmax)
    (hbud : Le K O.toCone (K.add Qmax
      (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (e D1 D2 D3 : R) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (AgmonAbsorb.c3 K (castN K 16)) (AgmonAbsorb.q5 K Zb))
      (K.mul (AgmonAbsorb.c3 K (castN K 9)) (K.mul (RootYoung.four K) (K.mul (AgmonAbsorb.c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (AgmonAbsorb.q5 K Zb))
      (K.mul (castN K 9) (K.mul (RootYoung.four K) (K.mul (AgmonAbsorb.c3 K e) D2))))
    (H3 : Le K O.toCone (AgmonAbsorb.c3 K Zb) (K.mul (RootYoung.four K) (K.mul e D3)))
    (hε : Le K O.toCone (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
      (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (K.mul ν ν))
    (hE : Le K O.toCone (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))
        (fun s => ForceAbsorb.As K kz l (a s)) (fun s => ForceAbsorb.Bs K kz l (a s)) (n * k)) Emax)
    (t : Nat) (ht : t ≤ n) :
    Le K O.toCone (EnstGalerkin.Zs K l kz a (n * k + t)) Zb ∧
    Le K O.toCone (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))
        (fun s => ForceAbsorb.As K kz l (a s)) (fun s => ForceAbsorb.Bs K kz l (a s)) (n * k + t))
      (K.add Emax (K.mul (castN K t) (K.mul h (K.mul (K.mul ι ι)
          (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108))
              (K.add D1 (K.mul (AgmonAbsorb.c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3)))))))) := by
  have w := H2LargeLe.h2_large_le K O inv mul_inv h10 l kz hd h1 Mm hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb
    (fun s => a (n * k + s)) (fun s => N (n * k + s)) (fun s => hN0 (n * k + s)) (fun s => hN (n * k + s))
    (fun s r => hs (n * k + s) r) choice n
    (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ hQ (le_refl' K O.toCone _)) hbud)
    e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε t ht
  exact ⟨w.1, le_trans' K O.toCone _ _ _ w.2 (le_add' K O.toCone _ _ _ _ hE (le_refl' K O.toCone _))⟩

end Gen

end WindowHyps

#print axioms WindowHyps.window_hyps
