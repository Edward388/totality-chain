/-
  ym/RPFlow — T45, G39: reflection positivity along the Migdal flow: if 1 :: cf ∈ Cone(r) then the plaquette weight
  s + s·Σ_{n≥1} cf_n χ_n (s ≥ 0) is reflection positive on unit quaternions (rp_of_cone); in particular for every step
  j of the flow started in Cone(2⁻⁸) (rp_flow_j). Lean 4 core only, no axioms.
-/
import ym.RPDot
import ym.MigdalDecay

namespace RPFlow

open DetChain YMChain CxPair RPDot LinkIntegral

variable {R : Type} (K : CRing R) (O : ORing K) (F : OField.OF K O)

theorem rp_of_cone (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r : R) (cf : List R)
    (hcf : ConeBound.Bd K O r 0 (K.one :: cf)) (Fx : SU R → R) (xs : List (SU R))
    (hu : ∀ x, memL x xs → snrm K x = K.one) (s : R) (hs : O.le K.zero s) :
    O.le K.zero (Q K Fx xs (fun x y => K.add s (K.mul s (SU2Char.dot K 1 cf (fun n => chiK K n x y))))) :=
  rp_weight K O F h1 h10 Fx xs hu s hs cf (fun c hc => ConeBound.Bd_nn K O r 0 _ hcf c (Or.inr hc))

/-- **every step of the flow from Cone(2⁻⁸) gives a reflection-positive weight** -/
theorem rp_flow_j (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (a : List R) (ha : ConeBound.Bd K O (pwR K h 8) 0 (K.one :: a)) (L j : Nat) (Fx : SU R → R) (xs : List (SU R))
    (hu : ∀ x, memL x xs → snrm K x = K.one) (s : R) (hs : O.le K.zero s) :
    O.le K.zero (Q K Fx xs (fun x y => K.add s (K.mul s (SU2Char.dot K 1 (MigdalCone.mkIt K O F L a j) (fun n => chiK K n x y))))) :=
  rp_of_cone K O F h1 h10 _ _ (MigdalDecay.mk_decay K O F h1 h10 h hh h0 a ha L j) Fx xs hu s hs

end RPFlow

#print axioms RPFlow.rp_of_cone
#print axioms RPFlow.rp_flow_j
