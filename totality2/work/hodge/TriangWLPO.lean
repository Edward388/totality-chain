/-
  hodge/TriangWLPO.lean — T41 goal HC-T1o: why the existence cell of the Hodge statement is ¬¬∃ T. For a complex
  number c (a Cauchy sequence) the equation c·z₀⁰ = 0 cuts out X_c ⊂ ℙ⁰, which is smooth of dimension 0 (the
  empty minor is 1, the 1×1 minor is ∂/∂z₀ of a constant, i.e. 0). X_c has the point [1] if lim c = 0 and no point
  otherwise. A triangulation T of X_c decides this: T.K = [] forces X_c empty (TriangNil.nil_empty), and a simplex
  in T.K gives a point of X_c (its value at the vertex 0). So "every smooth projective X has a triangulation"
  implies WLPO for the chain's complex numbers (lim c = 0 or not), which no proof without axioms gives.
    zs, ins_zs, pt_of_mem, pos1, leq_refl, gn1, ev1, jz, eqc_congr, ev_pt, cauchy_one, pt_one, lt1, lenN1,
    smooth_c, wlpo_of_triang
  Lean 4 core plus hodge/TriangPt0.
-/
import hodge.TriangPt0

namespace TriangWLPO
open Open.HodgeF LibRat Open.RQ TriangNil TriangPt0

/-- every smooth projective X ⊂ ℙᴺ has a C¹ triangulation (the form without double negation) -/
def TriangExists : Prop := ∀ N n eqs, SmoothProj N n eqs → ∃ T : Triang, IsTriang N eqs T

/-- WLPO for the chain's complex numbers: lim c = 0 or not. -/
def WLPOC : Prop := ∀ c : CR, CauchyC c → EqC c zeroC ∨ ¬ EqC c zeroC

def oneC : CR := fun _ => gone

/-- X_c = {c·z₀⁰ = 0} ⊂ ℙ⁰ -/
def eqC0 (c : CR) : List CPoly := [[(c, [0])]]

/-- the vertex 0 of Δᵈ -/
def zs : Nat → List Q
  | 0 => []
  | d + 1 => zeroQ :: zs d

theorem zs_len : ∀ d, (zs d).length = d
  | 0 => rfl
  | d + 1 => congrArg Nat.succ (zs_len d)

theorem zs_mem : ∀ d x, x ∈ zs d → x = zeroQ
  | 0, _, h => nomatch h
  | d + 1, x, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact zs_mem d x h'

theorem zs_sum : ∀ d, (zs d).foldl addQ zeroQ = zeroQ
  | 0 => rfl
  | d + 1 => by
    show (zs d).foldl addQ (addQ zeroQ zeroQ) = zeroQ
    rw [zero_add_q]
    exact zs_sum d

theorem ins_zs (d : Nat) : InSimplex d (zs d) :=
  ⟨zs_len d, fun x hx => by rw [zs_mem d x hx]; exact le_zero_of_nn ⟨0, rfl⟩,
   by show leQ ((zs d).foldl addQ zeroQ) oneQ
      rw [zs_sum d]
      exact le_zero_of_nn ⟨1, rfl⟩⟩

/-- a simplex of a triangulation gives a point of X -/
theorem pt_of_mem (N : Nat) (eqs : List CPoly) (T : Triang) (hT : IsTriang N eqs T) (s : Simp) (hs : s ∈ T.K) :
    ∃ z, PtX N eqs z :=
  ⟨(T.sig s).map (zs (T.sig s).d), (hT.2.2.1 s hs).2.2 (zs (T.sig s).d) (ins_zs _)⟩

theorem pos1 : PosQ oneQ := by
  show (0 : Int) < oneQ.num
  have e : oneQ.num = 1 := rfl
  rw [e]
  show Int.NonNeg (1 - (0 + 1))
  exact Int.NonNeg.mk 0

theorem leq_refl (x : Q) : leQ x x := by
  show Int.NonNeg (x.num * Int.ofNat x.den - x.num * Int.ofNat x.den)
  have e : x.num * Int.ofNat x.den - x.num * Int.ofNat x.den = 0 := by lib_int
  rw [e]
  exact Int.NonNeg.mk 0

theorem gn1 : gnorm2 gone = mulQ oneQ oneQ := by
  show ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero) = ratR.mul ratR.one ratR.one
  lib_ring

/-- c·1·1 + 0 = c at each approximation -/
theorem ev1 (x : GQ) : gadd gzero (gmul x (gmul gone gone)) = x := by
  obtain ⟨p, q⟩ := x
  have h1 : addQ zeroQ (subQ (mulQ p (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ)))
      (mulQ q (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ)))) = p := by
    show ratR.add ratR.zero (ratR.add (ratR.mul p (ratR.add (ratR.mul ratR.one ratR.one)
        (ratR.neg (ratR.mul ratR.zero ratR.zero))))
      (ratR.neg (ratR.mul q (ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.zero ratR.one))))) = p
    lib_ring
  have h2 : addQ zeroQ (addQ (mulQ p (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ)))
      (mulQ q (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ)))) = q := by
    show ratR.add ratR.zero (ratR.add (ratR.mul p (ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.zero ratR.one)))
      (ratR.mul q (ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul ratR.zero ratR.zero))))) = q
    lib_ring
  show (addQ zeroQ (subQ (mulQ p (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ)))
      (mulQ q (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ)))),
    addQ zeroQ (addQ (mulQ p (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ)))
      (mulQ q (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ))))) = (p, q)
  rw [h1, h2]

/-- the 1×1 Jacobian minor of X_c: (0 + (0·c)·1·1)·1 + 0 = 0 -/
theorem jz (x : GQ) : gadd gzero (gmul (gadd gzero (gmul (gmul (gnat 0) x) (gmul gone gone))) gone) = gzero := by
  obtain ⟨p, q⟩ := x
  have h1 : addQ zeroQ (subQ (mulQ (addQ zeroQ (subQ (mulQ (subQ (mulQ zeroQ p) (mulQ zeroQ q))
        (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ)))
      (mulQ (addQ (mulQ zeroQ q) (mulQ zeroQ p)) (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ))))) oneQ)
      (mulQ (addQ zeroQ (addQ (mulQ (subQ (mulQ zeroQ p) (mulQ zeroQ q)) (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ)))
        (mulQ (addQ (mulQ zeroQ q) (mulQ zeroQ p)) (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ))))) zeroQ)) = zeroQ := by
    show ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero p)
          (ratR.neg (ratR.mul ratR.zero q))) (ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul ratR.zero ratR.zero))))
        (ratR.neg (ratR.mul (ratR.add (ratR.mul ratR.zero q) (ratR.mul ratR.zero p))
          (ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.zero ratR.one)))))) ratR.one)
      (ratR.neg (ratR.mul (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero p) (ratR.neg (ratR.mul ratR.zero q)))
          (ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.zero ratR.one)))
        (ratR.mul (ratR.add (ratR.mul ratR.zero q) (ratR.mul ratR.zero p))
          (ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul ratR.zero ratR.zero)))))) ratR.zero))) = ratR.zero
    lib_ring
  have h2 : addQ zeroQ (addQ (mulQ (addQ zeroQ (subQ (mulQ (subQ (mulQ zeroQ p) (mulQ zeroQ q))
        (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ)))
      (mulQ (addQ (mulQ zeroQ q) (mulQ zeroQ p)) (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ))))) zeroQ)
      (mulQ (addQ zeroQ (addQ (mulQ (subQ (mulQ zeroQ p) (mulQ zeroQ q)) (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ)))
        (mulQ (addQ (mulQ zeroQ q) (mulQ zeroQ p)) (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ))))) oneQ)) = zeroQ := by
    show ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero p)
          (ratR.neg (ratR.mul ratR.zero q))) (ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul ratR.zero ratR.zero))))
        (ratR.neg (ratR.mul (ratR.add (ratR.mul ratR.zero q) (ratR.mul ratR.zero p))
          (ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.zero ratR.one)))))) ratR.zero)
      (ratR.mul (ratR.add ratR.zero (ratR.add (ratR.mul (ratR.add (ratR.mul ratR.zero p) (ratR.neg (ratR.mul ratR.zero q)))
          (ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.zero ratR.one)))
        (ratR.mul (ratR.add (ratR.mul ratR.zero q) (ratR.mul ratR.zero p))
          (ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul ratR.zero ratR.zero)))))) ratR.one)) = ratR.zero
    lib_ring
  show (addQ zeroQ (subQ (mulQ (addQ zeroQ (subQ (mulQ (subQ (mulQ zeroQ p) (mulQ zeroQ q))
        (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ)))
      (mulQ (addQ (mulQ zeroQ q) (mulQ zeroQ p)) (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ))))) oneQ)
      (mulQ (addQ zeroQ (addQ (mulQ (subQ (mulQ zeroQ p) (mulQ zeroQ q)) (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ)))
        (mulQ (addQ (mulQ zeroQ q) (mulQ zeroQ p)) (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ))))) zeroQ)),
    addQ zeroQ (addQ (mulQ (addQ zeroQ (subQ (mulQ (subQ (mulQ zeroQ p) (mulQ zeroQ q))
        (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ)))
      (mulQ (addQ (mulQ zeroQ q) (mulQ zeroQ p)) (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ))))) zeroQ)
      (mulQ (addQ zeroQ (addQ (mulQ (subQ (mulQ zeroQ p) (mulQ zeroQ q)) (addQ (mulQ oneQ zeroQ) (mulQ zeroQ oneQ)))
        (mulQ (addQ (mulQ zeroQ q) (mulQ zeroQ p)) (subQ (mulQ oneQ oneQ) (mulQ zeroQ zeroQ))))) oneQ))) = (zeroQ, zeroQ)
  rw [h1, h2]

/-- EqC to 0 depends only on the approximations -/
theorem eqc_congr (u v : CR) (h : ∀ n, u n = v n) (hv : EqC v zeroC) : EqC u zeroC := fun η hη =>
  match hv η hη with
  | ⟨N, hN⟩ => ⟨N, fun n hn => by
      show leQ (gnorm2 (gsub (u n) gzero)) (mulQ (addQ zeroQ η) (addQ zeroQ η))
      rw [h n]
      exact hN n hn⟩

/-- the equation of X_c evaluated at any one-entry vector is c -/
theorem ev_pt (c : CR) (w : CR) (n : Nat) : evalC [(c, [0])] [w] n = c n := by
  show gadd gzero (gmul (c n) (gmul gone gone)) = c n
  exact ev1 (c n)

theorem cauchy_one : CauchyC oneC := fun e _ => ⟨0, fun _ _ _ _ => by
  show leQ (gnorm2 (gsub gone gone)) (mulQ e e)
  rw [gsub_self, gnorm2_zero]
  exact le_zero_of_nn (ratPos.nn_sq e)⟩

/-- lim c = 0 gives the point [1] of X_c -/
theorem pt_one (c : CR) (h0 : EqC c zeroC) : PtX 0 (eqC0 c) [oneC] := by
  refine ⟨rfl, fun x hx => ?_, ⟨oneC, List.Mem.head _, oneQ, pos1, 0, fun n _ => ?_⟩, fun f hf => ?_⟩
  · cases hx with
    | head => exact cauchy_one
    | tail _ h => exact nomatch h
  · show leQ (mulQ oneQ oneQ) (gnorm2 gone)
    rw [gn1]
    exact leq_refl _
  · cases hf with
    | head => exact eqc_congr _ c (ev_pt c oneC) h0
    | tail _ h => exact nomatch h

theorem lt1 : ∀ r : Nat, r < 1 → r = 0
  | 0, _ => rfl
  | k + 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero k)

theorem lenN1 : ∀ (l : List Nat), l.length = 1 → ∃ r, l = [r]
  | [], h => Nat.noConfusion h
  | [r], _ => ⟨r, rfl⟩
  | _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)

/-- **X_c ⊂ ℙ⁰ is smooth projective of dimension 0.** -/
theorem smooth_c (c : CR) (hc : CauchyC c) : SmoothProj 0 0 (eqC0 c) := by
  refine ⟨Nat.le_refl 0, fun f hf => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · cases hf with
    | head =>
      refine ⟨fun m hm => ?_, 0, fun m hm => ?_⟩
      · cases hm with
        | head => exact hc
        | tail _ h => exact nomatch h
      · cases hm with
        | head => rfl
        | tail _ h => exact nomatch h
    | tail _ h => exact nomatch h
  · exact ⟨[], [], rfl, rfl, trivial, trivial, oneQ, pos1, 0, fun n _ => by
      show leQ (mulQ oneQ oneQ) (gnorm2 gone)
      rw [gn1]
      exact leq_refl _⟩
  · intro rows cols hr hcl hir hic
    obtain ⟨r, rfl⟩ := lenN1 rows hr
    obtain ⟨k, rfl⟩ := lenN1 cols hcl
    have hr0 : r = 0 := lt1 r hir
    have hk0 : k = 0 := lt1 k hic
    subst hr0
    subst hk0
    obtain ⟨w, rfl⟩ := len1 z hz.1
    exact eqc_congr _ zeroC (fun n => jz (c n)) (distc_self zeroC zeroQ)

theorem list_cases {α : Type} : ∀ l : List α, l = [] ∨ ∃ s r, l = s :: r
  | [] => Or.inl rfl
  | s :: r => Or.inr ⟨s, r, rfl⟩

/-- **Every smooth projective X has a triangulation ⇒ WLPO for the chain's complex numbers.** -/
theorem wlpo_of_triang (h : TriangExists) : WLPOC := fun c hc =>
  match h 0 0 (eqC0 c) (smooth_c c hc) with
  | ⟨T, hT⟩ =>
    match list_cases T.K with
    | Or.inl hK => Or.inr (fun h0 => nil_empty 0 (eqC0 c) T hT hK oneQ pos1 [oneC] (pt_one c h0))
    | Or.inr ⟨s, r, hK⟩ =>
      match pt_of_mem 0 (eqC0 c) T hT s (by rw [hK]; exact List.Mem.head r) with
      | ⟨z, hz⟩ =>
        match len1 z hz.1 with
        | ⟨w, hw⟩ => Or.inl (eqc_congr c (evalC [(c, [0])] [w]) (fun n => (ev_pt c w n).symm)
            (hw ▸ hz.2.2.2 [(c, [0])] (List.Mem.head _)))

end TriangWLPO

#print axioms TriangWLPO.zs_len
#print axioms TriangWLPO.zs_mem
#print axioms TriangWLPO.zs_sum
#print axioms TriangWLPO.ins_zs
#print axioms TriangWLPO.pt_of_mem
#print axioms TriangWLPO.pos1
#print axioms TriangWLPO.leq_refl
#print axioms TriangWLPO.gn1
#print axioms TriangWLPO.ev1
#print axioms TriangWLPO.jz
#print axioms TriangWLPO.eqc_congr
#print axioms TriangWLPO.ev_pt
#print axioms TriangWLPO.cauchy_one
#print axioms TriangWLPO.pt_one
#print axioms TriangWLPO.lt1
#print axioms TriangWLPO.lenN1
#print axioms TriangWLPO.smooth_c
#print axioms TriangWLPO.list_cases
#print axioms TriangWLPO.wlpo_of_triang
