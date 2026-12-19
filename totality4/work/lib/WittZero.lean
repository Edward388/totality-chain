/-
  lib/WittZero.lean — T46 shared library: the coordinate 0 of the Witt operations is the ring operation on coordinates 0,
  over every commutative ring (lib/WittAny) and every commutative ring up to an equivalence (lib/WittSR).
    ghost0         w_0(x) = x_0
    op_zero        (E at X)_0 = E evaluated at the coordinates X_0
    wadd0, wmul0, wneg0          (a + b)_0 = a_0 + b_0,  (a b)_0 = a_0 b_0,  (−a)_0 = −a_0
    op_zero_s, wadd0_s, wmul0_s, wneg0_s     the same up to the equivalence
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittSR

namespace LibWittZero
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibCReal LibSRingEv LibWittSR

theorem ghost0 {R : Type} (K : CRing R) (k : Nat) (x : Nat → R) : ghost K k x 0 = x 0 := by
  show K.add (K.mul K.one (K.mul K.one (x 0))) K.zero = x 0; lib_ring

variable {k : Nat} (hp : Prime1 (k + 1))

section Eq
variable {S : Type} (L : CRing S)

/-- **The coordinate 0 of E at X.** -/
theorem op_zero (E : Ex) (X : V3 → Nat → S) : opW hp L E X 0 = evE L (fun j => X j 0) E := by
  rw [← ghost0 L k (opW hp L E X), op_ghost]
  exact evE_ext L _ _ (fun j => ghost0 L k (X j)) E

theorem wadd0 (a b : Nat → S) : wadd hp L a b 0 = L.add (a 0) (b 0) := op_zero hp L _ _
theorem wmul0 (a b : Nat → S) : wmul hp L a b 0 = L.mul (a 0) (b 0) := op_zero hp L _ _
theorem wneg0 (a : Nat → S) : wneg hp L a 0 = L.neg (a 0) := op_zero hp L _ _

end Eq

section Sr
variable {T : Type} (S : SRing T)

def evES (ρ : V3 → T) : Ex → T
  | .v j => ρ j
  | .zero => S.zero
  | .one => S.one
  | .add a b => S.add (evES ρ a) (evES ρ b)
  | .mul a b => S.mul (evES ρ a) (evES ρ b)
  | .neg a => S.neg (evES ρ a)

theorem evES_shm {R : Type} {K : CRing R} (φ : SHm K S) (ρ : V3 → R) : ∀ E, S.eqv (φ.f (evE K ρ E)) (evES S (fun j => φ.f (ρ j)) E)
  | .v _ => S.refl _
  | .zero => φ.zero
  | .one => φ.one
  | .add a b => S.trans (φ.add _ _) (S.add_congr (evES_shm φ ρ a) (evES_shm φ ρ b))
  | .mul a b => S.trans (φ.mul _ _) (S.mul_congr (evES_shm φ ρ a) (evES_shm φ ρ b))
  | .neg a => S.trans (shm_neg S φ _) (S.neg_congr (evES_shm φ ρ a))

theorem evES_congr (ρ ρ' : V3 → T) (h : ∀ j, S.eqv (ρ j) (ρ' j)) : ∀ E, S.eqv (evES S ρ E) (evES S ρ' E)
  | .v j => h j
  | .zero => S.refl _
  | .one => S.refl _
  | .add a b => S.add_congr (evES_congr ρ ρ' h a) (evES_congr ρ ρ' h b)
  | .mul a b => S.mul_congr (evES_congr ρ ρ' h a) (evES_congr ρ ρ' h b)
  | .neg a => S.neg_congr (evES_congr ρ ρ' h a)

/-- **The coordinate 0 of E at X, up to the equivalence.** -/
theorem op_zero_s (E : Ex) (X : V3 → Nat → T) : S.eqv (opS hp S E X 0) (evES S (fun j => X j 0) E) := by
  let B := tw hp (3 * (0 + 1))
  let φ := evTS S hp (asg X) (3 * (0 + 1))
  have e : wc B.F (Ph B.K k E (VV hp 0)) 0 = evE B.K (fun j => VV hp 0 j 0) E := by
    rw [← ghost0 B.K k (wc B.F (Ph B.K k E (VV hp 0))), wc_ghost B.F hp _ (adm_vv hp 0 E) 0]
    exact evE_ext B.K _ _ (fun j => ghost0 B.K k (VV hp 0 j)) E
  show S.eqv (φ.f _) _
  rw [e]
  exact S.trans (evES_shm S φ _ E) (evES_congr S _ _ (fun j => ev_vv_s hp S X 0 j 0 (Nat.zero_lt_succ 0)) E)

theorem wadd0_s (a b : Nat → T) : S.eqv (wadd_s hp S a b 0) (S.add (a 0) (b 0)) := op_zero_s hp S _ _
theorem wmul0_s (a b : Nat → T) : S.eqv (wmul_s hp S a b 0) (S.mul (a 0) (b 0)) := op_zero_s hp S _ _
theorem wneg0_s (a : Nat → T) : S.eqv (wneg_s hp S a 0) (S.neg (a 0)) := op_zero_s hp S _ _

end Sr
end LibWittZero

#print axioms LibWittZero.ghost0
#print axioms LibWittZero.op_zero
#print axioms LibWittZero.wadd0
#print axioms LibWittZero.wmul0
#print axioms LibWittZero.wneg0
#print axioms LibWittZero.evES
#print axioms LibWittZero.evES_shm
#print axioms LibWittZero.evES_congr
#print axioms LibWittZero.op_zero_s
#print axioms LibWittZero.wadd0_s
#print axioms LibWittZero.wmul0_s
#print axioms LibWittZero.wneg0_s
