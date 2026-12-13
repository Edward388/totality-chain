/-
  lib/TlatOldTn.lean — T46 shared library: the B_d-image ("oldform") predicate lib/TlatOldAL.OldBd is closed under
  the Hecke operator T_n when n is prime to the level N and to d:
    f = B_d g, g Gamma_0(N)-invariant  ⇒  T_n f = B_d (T_n g), T_n g Gamma_0(N)-invariant
  (lib/TlatTnComm.tn_bd and lib/TlatG0.hecke_lattice_G0).
    e12_G0     T^b ∈ Gamma_0(N)
    old_tn     OldBd N d f ⇒ OldBd N d (T_n f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldAL
import lib.TlatTnComm
import lib.TlatG0

namespace LibTlatOldTn
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibTlatBd
  LibTlatOldAL LibTlatTnComm LibTlatG0 LibCRTList

theorem e12_G0 (Nl : Int) (b : Int) : G0 Z Nl (e12 Z b) :=
  ⟨by show Z.add (Z.mul Z.one Z.one) (Z.neg (Z.mul b Z.zero)) = Z.one; lib_ring,
   ⟨Z.zero, by show Z.zero = Z.mul Nl Z.zero; lib_ring⟩⟩

section
variable {V : Type} (K : CRing V)

/-- **Oldforms are closed under T_n** for n + 1 prime to N and to d. -/
theorem old_tn (Nl d n : Nat) (hc : cop (n + 1) Nl) (hcd : cop d (n + 1)) (f : V × V → V)
    (hf : OldBd K (Nl : Int) d f) : OldBd K (Nl : Int) d (Tlat K n f) := by
  obtain ⟨g, hg, e⟩ := hf
  refine ⟨Tlat K n g, fun γ hγ ω => hecke_lattice_G0 K n Nl hc g hg γ hγ ω, fun ω => ?_⟩
  have e' : Tlat K n f ω = Tlat K n (Bd K d g) ω := by
    unfold Tlat
    exact sum_ext (toSemi K) _ _ (fun x => by rw [e (actC K (LibHeckeSum.Ut x) ω)]) _
  rw [e']
  exact tn_bd K n d hcd g (fun b ω => hg _ (e12_G0 (Nl : Int) b) ω) ω
end

end LibTlatOldTn

#print axioms LibTlatOldTn.e12_G0
#print axioms LibTlatOldTn.old_tn
