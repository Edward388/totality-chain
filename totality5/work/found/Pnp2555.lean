/-
  T330 piece 2555. found/Pnp2555 -- chain 6-7: H67 and its single-language form (iii) are equivalent.
  With both reductions now theorems (RedPP, Pnp2550; RedAA, Pnp2552), the bridge S5 -> S7 is exactly the step for
  Sig3Lang. From H67 to (iii): a decider of Sig3Lang outside InAccD gives S5 (the ACC0 collapse, Pnp2452.s5_of_sig3),
  H67 gives S7, and S7 puts Sig3Lang outside P/poly (np_red: Sig3Lang in P/poly would put every NP_RM language in
  P/poly). From (iii) to H67: S5 gives an NP_RM language outside InAccD, so Sig3Lang is outside InAccD (np_redA), (iii)
  puts it outside P/poly, and the P/poly collapse (Pnp2522.collapse_P) gives S7. So every form of the missing step
  is now one of: H67 <-> H67iii, H67iv -> H67iii, H67ii -> H67iv, (i) -> S7.
    * acc_sg, iii_of_h67, h67_of_iii, h67_iff_iii, h67_of_iv, o0_iff.
  CIC dependence: none.
-/
import found.Pnp2552
namespace Found.Pnp2555
set_option autoImplicit false
open LibAccSig3Bin (Sig3Lang)
open Found.Pnp2329 (InAccD S5 S7 O0)

theorem acc_sg (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y) (hn : Not (InAccD L)) :
    Not (InAccD Found.Pnp2525.sg) := fun hs =>
  hn (Found.Pnp2456.acc_ext _ _ (Found.Pnp2525.sg_L L hL) hs)

/-- **H67 gives the single-language form (iii).** -/
theorem iii_of_h67 (h : Found.Pnp2505.H67) : Found.Pnp2507.H67iii := fun L hL hn hp => by
  have ⟨L', hL', hn'⟩ := h (Found.Pnp2452.s5_of_sig3 Found.Pnp2456.phi0 Found.Pnp2463.bf_phi0 (acc_sg L hL hn))
  exact hn' (Found.Pnp2550.np_red L' hL' (Found.Pnp2522.ppoly_congr _ _ (Found.Pnp2525.L_sg L hL) hp))

/-- **The single-language form (iii) gives H67.** -/
theorem h67_of_iii (h : Found.Pnp2507.H67iii) : Found.Pnp2505.H67 := fun h5 => by
  have ⟨L, hL, hn⟩ := h5
  exact Found.Pnp2522.collapse_P Found.Pnp2525.sg Found.Pnp2456.bridge
    (h Found.Pnp2525.sg Found.Pnp2456.bridge (fun hs => hn (Found.Pnp2552.np_redA L hL hs)))

theorem h67_iff_iii : Found.Pnp2505.H67 <-> Found.Pnp2507.H67iii := ⟨iii_of_h67, h67_of_iii⟩

/-- Form (iv) gives H67. -/
theorem h67_of_iv (h : Found.Pnp2509.H67iv) : Found.Pnp2505.H67 := h67_of_iii (Found.Pnp2550.iv_iii' h)

/-- **The whole chain in one line**: Sig3Lang outside InAccD and H67 give O0, and H67 can be replaced by (iii). -/
theorem o0_iff (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y) (hn : Not (InAccD L)) :
    (Found.Pnp2505.H67 -> O0) /\ (Found.Pnp2507.H67iii -> O0) :=
  ⟨fun h => Found.Pnp2522.o0_of_sig3_iii L hL hn (iii_of_h67 h), fun h => Found.Pnp2522.o0_of_sig3_iii L hL hn h⟩

end Found.Pnp2555

#print axioms Found.Pnp2555.acc_sg
#print axioms Found.Pnp2555.iii_of_h67
#print axioms Found.Pnp2555.h67_of_iii
#print axioms Found.Pnp2555.h67_iff_iii
#print axioms Found.Pnp2555.h67_of_iv
#print axioms Found.Pnp2555.o0_iff
