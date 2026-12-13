/-
  lang/LayerRootSeq — ring identities in the layer ℤ[y]/(G) give an AlgClos.RootSeq (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG9c-8c). For G = g ++ [1], a monic Q = rv Cs ++ [1] (coefficients Cs top-down, lang/HqEv) and x_N ∈ ℤ[y]/(G) with
      hq(x_N; 1) = ι(ℓ)^N F_N,    x_(N+1) = x_N + ι(ℓ)^N e_N
  the reduced representatives of x_N form a compatible root sequence of Q modulo (G, ℓ^N) (layer_root_seq), by
  lang/HcompEv, lang/ClassEqW and lang/RootSeqLayer. With the division function of lang/LayerDiv this turns the
  conjugate numerators of lang/ConjRootSeq into a root sequence (conj_layer_root_seq).
    map_app1, map_rv, ev_layer, layer_root_seq, conj_layer_root_seq
  Lean 4 core plus lang/LayerDiv, lang/HqEv; proofs by hand (lib_ring), no axioms.
-/
import lang.LayerDiv
import lang.HqEv
import lib.RingTac

namespace LayerRootSeq

open DetChain LibRing HomVal
open LibInt (intR)
open LibPoly (ev)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open HqEv (rv)

theorem map_app1 {α β : Type} (f : α → β) (c : α) : ∀ l : List α, (l ++ [c]).map f = l.map f ++ [f c]
  | [] => rfl
  | a :: l => congrArg (List.cons (f a)) (map_app1 f c l)

theorem map_rv {α β : Type} (f : α → β) : ∀ l : List α, (rv l).map f = rv (l.map f)
  | [] => rfl
  | c :: l => (map_app1 f c (rv l)).trans (congrArg (fun t => t ++ [f c]) (map_rv f l))

/-- evaluating the monic rv Cs ++ [1] in the layer is the Horner scheme hq with top-down coefficients. -/
theorem ev_layer (g Cs : List Int) (x : QT intR intZT g) :
    ev (qRing intR intZT g) ((rv Cs ++ [intR.one]).map (iota intR intZT g).f) x
      = hq (qRing intR intZT g) x (qRing intR intZT g).one 0 (Cs.map (iota intR intZT g).f) (qRing intR intZT g).one := by
  rw [HqEv.hq_ev, map_app1, map_rv]
  all_goals rfl

/-- **ring identities in the layer give a compatible root sequence.** -/
theorem layer_root_seq (g Cs : List Int) (L : Nat) (x : Nat → QT intR intZT g)
    (h1 : ∀ N, Exists fun F : QT intR intZT g =>
      hq (qRing intR intZT g) (x N) (qRing intR intZT g).one 0 (Cs.map (iota intR intZT g).f) (qRing intR intZT g).one
        = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) N) F)
    (h2 : ∀ N, Exists fun e : QT intR intZT g => x (N + 1)
      = (qRing intR intZT g).add (x N) ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) N) e)) :
    AlgClos.RootSeq L (rv Cs ++ [intR.one]) (g ++ [intR.one]) (fun N => (x N).1.1) := by
  intro N
  obtain ⟨F, hF⟩ := h1 N
  obtain ⟨e, he⟩ := h2 N
  refine ⟨?_, ?_⟩
  · refine ClassEqW.class_eqw g _ _ F.1 ?_
    rw [HcompEv.hcomp_ev, RootSeqLayer.qred_rep, ev_layer, hF, RootSeqLayer.iota_pow g L N, RootSeqLayer.qred_val]
  · apply RootSeqLayer.eqw_of
    refine ClassEqW.class_eqw g _ _ e.1 ?_
    rw [RootSeqLayer.qred_sub, RootSeqLayer.qred_rep, RootSeqLayer.qred_rep, he, RootSeqLayer.iota_pow g L N,
      RootSeqLayer.qred_val]
    lib_ring

/-- **the conjugate numerators give a root sequence in the layer.** -/
theorem conj_layer_root_seq (g : List Int) (l' k : Nat)
    (IC : ∀ (z c c0 : QT intR intZT g) (cs : List (QT intR intZT g)),
      hq (qRing intR intZT g) z ((iota intR intZT g).f (Int.ofNat (l' + 2))) 0 (c0 :: cs) (qRing intR intZT g).one
        = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (cs.length + 1)) c →
      Exists fun a : QT intR intZT g => z = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) a)
    (u : QT intR intZT g) (C0 : Int) (Cs : List Int) (z u' : Nat → QT intR intZT g)
    (hz : ∀ N, Exists fun E : QT intR intZT g =>
      hq (qRing intR intZT g) (z N)
          ((qRing intR intZT g).mul u (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) k)) 0
          ((C0 :: Cs).map (iota intR intZT g).f) (qRing intR intZT g).one
        = (qRing intR intZT g).mul
            (pw (qRing intR intZT g) (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) k)
              ((Cs.map (iota intR intZT g).f).length + 1))
            ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) N) E))
    (hzs : ∀ N, Exists fun e : QT intR intZT g => z (N + 1) = (qRing intR intZT g).add (z N)
      ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (k + N)) e))
    (hu : ∀ N, Exists fun t : QT intR intZT g => (qRing intR intZT g).mul (u' N) u
      = (qRing intR intZT g).add (qRing intR intZT g).one
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) N) t)) :
    AlgClos.RootSeq (l' + 2) (rv (C0 :: Cs) ++ [intR.one]) (g ++ [intR.one])
      (fun N => ((qRing intR intZT g).mul (u' N) (ConjRootSeq.dvk (LayerDiv.dvL g (l' + 2)) k (z N))).1.1) := by
  have H := ConjRootSeq.conj_root_seq (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2)))
    (fun x hx => ScalarQ.l_nzd g l' x hx) IC (LayerDiv.dvL g (l' + 2))
    (fun z a hz => LayerDiv.hdv g (l' + 2) (Nat.zero_lt_succ _) z a hz) k u ((iota intR intZT g).f C0)
    (Cs.map (iota intR intZT g).f) z u' hz hzs hu
  exact layer_root_seq g (C0 :: Cs) (l' + 2) _ (fun N => (H N).1) (fun N => (H N).2)

end LayerRootSeq

#print axioms LayerRootSeq.map_app1
#print axioms LayerRootSeq.map_rv
#print axioms LayerRootSeq.ev_layer
#print axioms LayerRootSeq.layer_root_seq
#print axioms LayerRootSeq.conj_layer_root_seq
