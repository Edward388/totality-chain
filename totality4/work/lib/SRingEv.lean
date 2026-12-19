/-
  lib/SRingEv.lean — T46 shared library: evaluation of polynomials in a commutative ring up to an equivalence relation
  (lib/CReal's SRing), e.g. rings whose elements are sequences compared componentwise by an equivalence.
    add_zero_s, mul_zero_s, add4_s, mul_lcomm_s, add_mul_s      rearrangements up to the equivalence
    SHm K S          maps from a commutative ring K to S that respect +, ·, 0, 1 up to the equivalence
    shcomp           an SHm after a homomorphism of commutative rings
    elS, elS_add, elS_mul, elS_trim       evaluation of coefficient lists
    evS φ v          the SHm K[X] → S with c ↦ φ c, X ↦ v;  evS_C, evS_X, evS_congr (in φ and v)
    shm_ext          two SHm from K[X] that agree on constants and on X agree everywhere
    evTS S v m       Z[X_0, …, X_(m−1)] → S with X_i ↦ v_i (lib/FrobTower); evTS_vr, tw_ext_s
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobTower
import lib.CReal

namespace LibSRingEv
open DetChain LibRing LibZp LibPoly LibPolyNorm LibPolyCRing LibPolyEv LibRingHm LibFrobRing LibFrobTower LibCReal LibInt

section Alg
variable {T : Type} (S : SRing T)

theorem add_zero_s (x : T) : S.eqv (S.add x S.zero) x := S.trans (S.add_comm x S.zero) (S.zero_add x)

theorem add_zero_r (a b : T) (h : S.eqv b S.zero) : S.eqv (S.add a b) a :=
  S.trans (S.add_congr (S.refl a) h) (add_zero_s S a)

theorem dbl_zero (a : T) (h : S.eqv a (S.add a a)) : S.eqv a S.zero :=
  S.trans (S.symm (add_zero_s S a)) (S.trans (S.add_congr (S.refl a) (S.symm (S.add_neg a)))
    (S.trans (S.symm (S.add_assoc a a (S.neg a))) (S.trans (S.add_congr (S.symm h) (S.refl _)) (S.add_neg a))))

theorem mul_zero_s (x : T) : S.eqv (S.mul x S.zero) S.zero :=
  dbl_zero S _ (S.trans (S.mul_congr (S.refl x) (S.symm (S.zero_add S.zero))) (S.distrib x S.zero S.zero))

theorem zero_mul_s (x : T) : S.eqv (S.mul S.zero x) S.zero := S.trans (S.mul_comm _ _) (mul_zero_s S x)

theorem add4_s (a b c d : T) : S.eqv (S.add (S.add a b) (S.add c d)) (S.add (S.add a c) (S.add b d)) :=
  S.trans (S.add_assoc a b (S.add c d)) (S.trans (S.add_congr (S.refl a) (S.symm (S.add_assoc b c d)))
    (S.trans (S.add_congr (S.refl a) (S.add_congr (S.add_comm b c) (S.refl d)))
      (S.trans (S.add_congr (S.refl a) (S.add_assoc c b d)) (S.symm (S.add_assoc a c (S.add b d))))))

theorem mul_lcomm_s (a b c : T) : S.eqv (S.mul a (S.mul b c)) (S.mul b (S.mul a c)) :=
  S.trans (S.symm (S.mul_assoc a b c)) (S.trans (S.mul_congr (S.mul_comm a b) (S.refl c)) (S.mul_assoc b a c))

theorem add_mul_s (a b c : T) : S.eqv (S.mul (S.add a b) c) (S.add (S.mul a c) (S.mul b c)) :=
  S.trans (S.mul_comm _ _) (S.trans (S.distrib c a b) (S.add_congr (S.mul_comm c a) (S.mul_comm c b)))

end Alg

/-- Maps that respect the ring operations up to the equivalence. -/
structure SHm {R T : Type} (K : CRing R) (S : SRing T) where
  f : R → T
  add : ∀ a b, S.eqv (f (K.add a b)) (S.add (f a) (f b))
  mul : ∀ a b, S.eqv (f (K.mul a b)) (S.mul (f a) (f b))
  one : S.eqv (f K.one) S.one
  zero : S.eqv (f K.zero) S.zero

def shcomp {R R' T : Type} {K : CRing R} {K' : CRing R'} {S : SRing T} (φ : SHm K' S) (ψ : Hm K K') : SHm K S where
  f a := φ.f (ψ.f a)
  add a b := by rw [ψ.add]; exact φ.add _ _
  mul a b := by rw [ψ.mul]; exact φ.mul _ _
  one := by rw [ψ.one]; exact φ.one
  zero := by rw [ψ.zero]; exact φ.zero

section El
variable {R T : Type} {K : CRing R} {S : SRing T} (φ : SHm K S)

def elS (v : T) : List R → T
  | [] => S.zero
  | c :: l => S.add (φ.f c) (S.mul v (elS v l))

theorem elS_add (v : T) : ∀ a b : List R, S.eqv (elS φ v (addP K a b)) (S.add (elS φ v a) (elS φ v b))
  | [], _b => S.symm (S.zero_add _)
  | _c :: _a, [] => S.symm (add_zero_s S _)
  | c :: a, d :: b => S.trans (S.add_congr (φ.add c d) (S.trans (S.mul_congr (S.refl v) (elS_add v a b)) (S.distrib _ _ _)))
      (add4_s S _ _ _ _)

theorem elS_mulC (v : T) (c : R) : ∀ a : List R, S.eqv (elS φ v (mulC K c a)) (S.mul (φ.f c) (elS φ v a))
  | [] => S.symm (mul_zero_s S _)
  | d :: a => S.trans (S.add_congr (φ.mul c d) (S.trans (S.mul_congr (S.refl v) (elS_mulC v c a)) (mul_lcomm_s S _ _ _)))
      (S.symm (S.distrib _ _ _))

theorem elS_mul (v : T) : ∀ a b : List R, S.eqv (elS φ v (mulP K a b)) (S.mul (elS φ v a) (elS φ v b))
  | [], b => S.symm (zero_mul_s S _)
  | c :: a, b => by
    show S.eqv (elS φ v (addP K (mulC K c b) (K.zero :: mulP K a b))) _
    refine S.trans (elS_add φ v _ _) (S.trans (S.add_congr (elS_mulC φ v c b) ?_) (S.symm (add_mul_s S _ _ _)))
    show S.eqv (S.add (φ.f K.zero) (S.mul v (elS φ v (mulP K a b)))) (S.mul (S.mul v (elS φ v a)) (elS φ v b))
    exact S.trans (S.add_congr φ.zero (S.mul_congr (S.refl v) (elS_mul v a b)))
      (S.trans (S.zero_add _) (S.symm (S.mul_assoc _ _ _)))

theorem elS_congr {v v' : T} (hv : S.eqv v v') : ∀ l : List R, S.eqv (elS φ v l) (elS φ v' l)
  | [] => S.refl _
  | _c :: l => S.add_congr (S.refl _) (S.mul_congr hv (elS_congr hv l))

end El

section Pol
variable {R T : Type} [DecidableEq R] {K : CRing R} {S : SRing T} (φ : SHm K S)

theorem elS_trim (v : T) : ∀ l : List R, S.eqv (elS φ v (trim K l)) (elS φ v l)
  | [] => S.refl _
  | c :: l => by
    have ih := elS_trim v l
    cases h : trim K l with
    | cons t ts =>
      rw [trim_cons_cons K c t l ts h]
      rw [h] at ih
      exact S.add_congr (S.refl _) (S.mul_congr (S.refl v) ih)
    | nil =>
      rw [h] at ih
      rw [trim_cons_nil K c l h]
      cases decEq c K.zero with
      | isFalse _ => exact S.add_congr (S.refl _) (S.mul_congr (S.refl v) ih)
      | isTrue h0 =>
        show S.eqv S.zero (S.add (φ.f c) (S.mul v (elS φ v l)))
        rw [h0]
        exact S.symm (S.trans (S.add_congr φ.zero (S.trans (S.mul_congr (S.refl v) (S.symm ih)) (mul_zero_s S v))) (S.zero_add _))

/-- **Evaluation** K[X] → S along φ at v. -/
def evS (v : T) : SHm (polyR K) S where
  f p := elS φ v p.1
  add _a _b := S.trans (elS_trim φ v _) (elS_add φ v _ _)
  mul _a _b := S.trans (elS_trim φ v _) (elS_mul φ v _ _)
  one := S.trans (elS_trim φ v _) (S.trans (S.add_congr φ.one (mul_zero_s S v)) (add_zero_s S _))
  zero := S.refl _

theorem evS_C (v : T) (c : R) : S.eqv ((evS φ v).f (Cp K c)) (φ.f c) :=
  S.trans (elS_trim φ v [c]) (add_zero_r S _ _ (mul_zero_s S v))

theorem evS_X (v : T) : S.eqv ((evS φ v).f (Xp K)) v :=
  S.trans (elS_trim φ v [K.zero, K.one]) (S.trans (S.add_congr φ.zero (S.mul_congr (S.refl v)
    (S.trans (S.add_congr φ.one (mul_zero_s S v)) (add_zero_s S _)))) (S.trans (S.zero_add _) (S.trans (S.mul_comm _ _) (S.one_mul v))))

theorem evS_congr (ψ : SHm K S) (hφ : ∀ c, S.eqv (φ.f c) (ψ.f c)) {v v' : T} (hv : S.eqv v v') (p : Pt K) :
    S.eqv ((evS φ v).f p) ((evS ψ v').f p) := by
  show S.eqv (elS φ v p.1) (elS ψ v' p.1)
  exact S.trans (elS_congr φ hv p.1) (go p.1)
  where
    go : ∀ l : List R, S.eqv (elS φ v' l) (elS ψ v' l)
      | [] => S.refl _
      | c :: l => S.add_congr (hφ c) (S.mul_congr (S.refl _) (go l))

theorem shm_ext_list (α β : SHm (polyR K) S) (hc : ∀ c, S.eqv (α.f (Cp K c)) (β.f (Cp K c))) (hx : S.eqv (α.f (Xp K)) (β.f (Xp K))) :
    ∀ l : List R, S.eqv (α.f (emb K l)) (β.f (emb K l))
  | [] => S.trans α.zero (S.symm β.zero)
  | c :: l => by
    rw [LibPtFactor.emb_cons]
    exact S.trans (α.add _ _) (S.trans (S.add_congr (hc c) (S.trans (α.mul _ _) (S.trans
      (S.mul_congr hx (shm_ext_list α β hc hx l)) (S.symm (β.mul _ _))))) (S.symm (β.add _ _)))

/-- **SHm from K[X] are determined by constants and X.** -/
theorem shm_ext (α β : SHm (polyR K) S) (hc : ∀ c, S.eqv (α.f (Cp K c)) (β.f (Cp K c))) (hx : S.eqv (α.f (Xp K)) (β.f (Xp K))) (p : Pt K) :
    S.eqv (α.f p) (β.f p) := by
  rw [← LibPtDomain.emb_self K p]; exact shm_ext_list α β hc hx p.1

end Pol

/-! ## The tower -/

section Tw
variable {T : Type} (S : SRing T)

def natS : Nat → T
  | 0 => S.zero
  | n + 1 => S.add S.one (natS n)

/-- Z → S. -/
def zS : Int → T
  | .ofNat n => natS S n
  | .negSucc n => S.neg (natS S (n + 1))

theorem natS_add (m : Nat) : ∀ n, S.eqv (natS S (m + n)) (S.add (natS S m) (natS S n))
  | 0 => S.symm (add_zero_s S _)
  | n + 1 => by
    show S.eqv (S.add S.one (natS S (m + n))) (S.add (natS S m) (S.add S.one (natS S n)))
    exact S.trans (S.add_congr (S.refl _) (natS_add m n)) (S.trans (S.symm (S.add_assoc _ _ _))
      (S.trans (S.add_congr (S.add_comm _ _) (S.refl _)) (S.add_assoc _ _ _)))

theorem natS_mul (m : Nat) : ∀ n, S.eqv (natS S (m * n)) (S.mul (natS S m) (natS S n))
  | 0 => S.symm (mul_zero_s S _)
  | n + 1 => by
    show S.eqv (natS S (m * n + m)) (S.mul (natS S m) (S.add S.one (natS S n)))
    exact S.trans (natS_add S (m * n) m) (S.trans (S.add_congr (natS_mul m n) (S.symm (S.trans (S.mul_comm _ _) (S.one_mul _))))
      (S.trans (S.add_comm _ _) (S.symm (S.distrib _ _ _))))

theorem neg_unique (a b : T) (h : S.eqv (S.add a b) S.zero) : S.eqv b (S.neg a) :=
  S.trans (S.symm (S.zero_add b)) (S.trans (S.add_congr (S.symm (S.trans (S.add_comm _ _) (S.add_neg a))) (S.refl b))
    (S.trans (S.add_assoc _ _ _) (S.trans (S.add_congr (S.refl _) h) (add_zero_s S _))))

theorem neg_zero_s : S.eqv (S.neg S.zero) S.zero := S.symm (neg_unique S S.zero S.zero (S.zero_add S.zero))

theorem neg_add_s (a b : T) : S.eqv (S.neg (S.add a b)) (S.add (S.neg a) (S.neg b)) :=
  S.symm (neg_unique S _ _ (S.trans (add4_s S _ _ _ _) (S.trans (S.add_congr (S.add_neg a) (S.add_neg b)) (S.zero_add _))))

theorem neg_mul_s (a b : T) : S.eqv (S.mul (S.neg a) b) (S.neg (S.mul a b)) :=
  neg_unique S _ _ (S.trans (S.symm (add_mul_s S _ _ _)) (S.trans (S.mul_congr (S.add_neg a) (S.refl b)) (zero_mul_s S b)))

theorem mul_neg_s (a b : T) : S.eqv (S.mul a (S.neg b)) (S.neg (S.mul a b)) :=
  S.trans (S.mul_comm _ _) (S.trans (neg_mul_s S b a) (S.neg_congr (S.mul_comm b a)))

theorem neg_neg_s (a : T) : S.eqv (S.neg (S.neg a)) a :=
  S.symm (neg_unique S (S.neg a) a (S.trans (S.add_comm _ _) (S.add_neg a)))

theorem zS_sNN : ∀ m n : Nat, S.eqv (zS S (Int.subNatNat m n)) (S.add (natS S m) (S.neg (natS S n)))
  | m, 0 => by
    rw [sNN_zero]
    exact S.symm (add_zero_r S _ _ (neg_zero_s S))
  | 0, n + 1 => S.symm (S.zero_add _)
  | m + 1, n + 1 => by
    rw [show Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n from sNN_add_k m n 1]
    refine S.trans (zS_sNN m n) ?_
    show S.eqv _ (S.add (S.add S.one (natS S m)) (S.neg (S.add S.one (natS S n))))
    exact S.symm (S.trans (S.add_congr (S.refl _) (neg_add_s S _ _)) (S.trans (add4_s S _ _ _ _)
      (S.trans (S.add_congr (S.add_neg S.one) (S.refl _)) (S.zero_add _))))

theorem zS_repr (x : Int) : S.eqv (zS S x) (S.add (natS S (pos x)) (S.neg (natS S (ng x)))) := by
  cases x with
  | ofNat n => exact S.symm (add_zero_r S _ _ (neg_zero_s S))
  | negSucc n => exact S.symm (S.zero_add _)

theorem zS_add (x y : Int) : S.eqv (zS S (intR.add x y)) (S.add (zS S x) (zS S y)) := by
  show S.eqv (zS S (x + y)) _
  rw [add_pn]
  refine S.trans (zS_sNN S _ _) (S.trans (S.add_congr (natS_add S _ _) (S.trans (S.neg_congr (natS_add S _ _)) (neg_add_s S _ _))) ?_)
  exact S.trans (add4_s S _ _ _ _) (S.add_congr (S.symm (zS_repr S x)) (S.symm (zS_repr S y)))

theorem expand_s (a b c d : T) : S.eqv (S.mul (S.add a (S.neg b)) (S.add c (S.neg d)))
    (S.add (S.add (S.mul a c) (S.mul b d)) (S.add (S.neg (S.mul a d)) (S.neg (S.mul b c)))) :=
  S.trans (add_mul_s S _ _ _) (S.trans (S.add_congr (S.distrib _ _ _) (S.distrib _ _ _))
    (S.trans (S.add_congr (S.add_congr (S.refl _) (mul_neg_s S a d))
      (S.add_congr (neg_mul_s S b c) (S.trans (neg_mul_s S b _) (S.trans (S.neg_congr (mul_neg_s S b d)) (neg_neg_s S _)))))
      (S.trans (S.add_congr (S.refl _) (S.add_comm _ _)) (add4_s S _ _ _ _))))

theorem zS_mul (x y : Int) : S.eqv (zS S (intR.mul x y)) (S.mul (zS S x) (zS S y)) := by
  show S.eqv (zS S (x * y)) _
  rw [mul_pn]
  refine S.trans (zS_sNN S _ _) (S.trans ?_ (S.symm (S.trans (S.mul_congr (zS_repr S x) (zS_repr S y)) (expand_s S _ _ _ _))))
  exact S.add_congr (S.trans (natS_add S _ _) (S.add_congr (natS_mul S _ _) (natS_mul S _ _)))
    (S.trans (S.neg_congr (S.trans (natS_add S _ _) (S.add_congr (natS_mul S _ _) (natS_mul S _ _)))) (neg_add_s S _ _))

/-- Z → S. -/
def zSH : SHm intR S where
  f := zS S
  add := zS_add S
  mul := zS_mul S
  one := add_zero_s S S.one
  zero := S.refl _

theorem shm_neg {R : Type} {K : CRing R} (α : SHm K S) (a : R) : S.eqv (α.f (K.neg a)) (S.neg (α.f a)) :=
  neg_unique S _ _ (S.trans (S.symm (α.add _ _)) (by rw [K.add_neg]; exact α.zero))

theorem shm_castN {R : Type} {K : CRing R} (α : SHm K S) : ∀ n, S.eqv (α.f (castN K n)) (natS S n)
  | 0 => α.zero
  | n + 1 => S.trans (α.add _ _) (S.add_congr α.one (shm_castN α n))

theorem zSH_ext (α : SHm intR S) : ∀ a : Int, S.eqv (α.f a) (zS S a)
  | .ofNat n => by
    have h := shm_castN S α n
    rw [castN_int] at h; exact h
  | .negSucc n => by
    show S.eqv (α.f (intR.neg (Int.ofNat (n + 1)))) (S.neg (natS S (n + 1)))
    refine S.trans (shm_neg S α _) (S.neg_congr ?_)
    have h := shm_castN S α (n + 1)
    rw [castN_int] at h; exact h

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **Z[X_0, …, X_(m−1)] → S with X_i ↦ v_i.** -/
def evTS (v : Nat → T) : ∀ m : Nat, SHm (tw hp m).K S
  | 0 => zSH S
  | m + 1 => letI := (tw hp m).dec
    evS (evTS v m) (v m)

theorem evTS_vr (v : Nat → T) : ∀ m i : Nat, i < m → S.eqv ((evTS S hp v m).f (vr hp m i)) (v i)
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | m + 1, i, h => by
    letI := (tw hp m).dec
    show S.eqv ((evS (evTS S hp v m) (v m)).f (cond (Nat.beq i m) _ _)) (v i)
    cases e : Nat.beq i m with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact evS_X _ _
    | false =>
      refine S.trans (evS_C _ _ _) (evTS_vr v m i ?_)
      cases Nat.lt_or_ge i m with
      | inl q => exact q
      | inr q => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) q) (Nat.ne_of_beq_eq_false e)

/-- **SHm from Z[X_0, …, X_(m−1)] are determined by the variables.** -/
theorem tw_ext_s : ∀ (m : Nat) (α β : SHm (tw hp m).K S), (∀ i, i < m → S.eqv (α.f (vr hp m i)) (β.f (vr hp m i))) →
    ∀ a, S.eqv (α.f a) (β.f a)
  | 0, α, β, _, a => S.trans (zSH_ext S α a) (S.symm (zSH_ext S β a))
  | m + 1, α, β, h, a => by
    letI := (tw hp m).dec
    have ev : ∀ i, i < m → vr hp (m + 1) i = Cp (tw hp m).K (vr hp m i) := fun i hi => by
      show cond (Nat.beq i m) _ _ = _
      cases e : Nat.beq i m with
      | true => exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl m)
      | false => rfl
    refine shm_ext α β (fun c => ?_) ?_ a
    · exact tw_ext_s m (shcomp α (cH (tw hp m).K)) (shcomp β (cH (tw hp m).K)) (fun i hi => by
        show S.eqv (α.f (Cp (tw hp m).K (vr hp m i))) (β.f (Cp (tw hp m).K (vr hp m i)))
        rw [← ev i hi]; exact h i (Nat.lt_succ_of_lt hi)) c
    · have e : vr hp (m + 1) m = Xp (tw hp m).K := by
        show cond (Nat.beq m m) _ _ = _
        rw [beq_refl']; rfl
      rw [← e]; exact h m (Nat.lt_succ_self m)

end Tw
end LibSRingEv

#print axioms LibSRingEv.add_zero_s
#print axioms LibSRingEv.add_zero_r
#print axioms LibSRingEv.dbl_zero
#print axioms LibSRingEv.mul_zero_s
#print axioms LibSRingEv.zero_mul_s
#print axioms LibSRingEv.add4_s
#print axioms LibSRingEv.mul_lcomm_s
#print axioms LibSRingEv.add_mul_s
#print axioms LibSRingEv.shcomp
#print axioms LibSRingEv.elS
#print axioms LibSRingEv.elS_add
#print axioms LibSRingEv.elS_mulC
#print axioms LibSRingEv.elS_mul
#print axioms LibSRingEv.elS_congr
#print axioms LibSRingEv.elS_trim
#print axioms LibSRingEv.evS
#print axioms LibSRingEv.evS_C
#print axioms LibSRingEv.evS_X
#print axioms LibSRingEv.evS_congr
#print axioms LibSRingEv.shm_ext_list
#print axioms LibSRingEv.shm_ext
#print axioms LibSRingEv.natS
#print axioms LibSRingEv.zS
#print axioms LibSRingEv.natS_add
#print axioms LibSRingEv.natS_mul
#print axioms LibSRingEv.neg_unique
#print axioms LibSRingEv.neg_zero_s
#print axioms LibSRingEv.neg_add_s
#print axioms LibSRingEv.neg_mul_s
#print axioms LibSRingEv.mul_neg_s
#print axioms LibSRingEv.neg_neg_s
#print axioms LibSRingEv.zS_sNN
#print axioms LibSRingEv.zS_repr
#print axioms LibSRingEv.zS_add
#print axioms LibSRingEv.expand_s
#print axioms LibSRingEv.zS_mul
#print axioms LibSRingEv.zSH
#print axioms LibSRingEv.shm_neg
#print axioms LibSRingEv.shm_castN
#print axioms LibSRingEv.zSH_ext
#print axioms LibSRingEv.evTS
#print axioms LibSRingEv.evTS_vr
#print axioms LibSRingEv.tw_ext_s
