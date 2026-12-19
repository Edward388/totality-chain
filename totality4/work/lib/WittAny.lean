/-
  lib/WittAny.lean — T46 shared library: the ring of p-typical Witt vectors over an arbitrary commutative ring, also of
  characteristic p.  Witt vectors are functions Nat → R and equality is equality of all coordinates.
    opW L E X         the Witt vector of the expression E at X, through Z[X_i, Y_i, Z_i]
    op_nat            naturality: φ(wc Φ) = opW L E (φ X) for homomorphisms φ from rings with a Frobenius lift
    op_hm             ring homomorphisms commute with opW
    op_sub            opW of a substituted expression is the composite of the operations
    op_id             an identity of commutative rings is an identity of Witt vectors
    wadd, wmul, wneg, wzero, wone      the operations, with 0 = (0, 0, …) and 1 = (1, 0, 0, …)
    w_add_assoc, w_add_comm, w_zero_add, w_add_neg, w_mul_assoc, w_mul_comm, w_one_mul, w_distrib      the ring laws
    wghost_add, wghost_mul             the ghost components are additive and multiplicative
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobTower
import lib.WittFun
import lib.WittFV
import lib.WittOps

namespace LibWittAny
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibWittExist LibFrobTower LibWittFun LibWittVT

/-! ## The variables -/

def cod : V3 → Nat → Nat
  | .x, i => 3 * i + 0
  | .y, i => 3 * i + 1
  | .z, i => 3 * i + 2

def lt3 : Nat → V3
  | 0 => .x
  | 1 => .y
  | _ + 2 => .z

/-- The assignment of the variable with number c. -/
def asg {R : Type} (X : V3 → Nat → R) (c : Nat) : R := X (lt3 (LibMod.md 3 c)) (LibMod.dv 3 c)

theorem asg_cod {R : Type} (X : V3 → Nat → R) (j : V3) (i : Nat) : asg X (cod j i) = X j i := by
  have u : ∀ r, r < 3 → asg X (3 * i + r) = X (lt3 r) i := fun r hr => by
    have q := LibMod.md_unique (n := 3) (q := i) (r := r) hr rfl
    show X (lt3 (LibMod.md 3 (3 * i + r))) (LibMod.dv 3 (3 * i + r)) = _
    rw [q.1, q.2]
  cases j with
  | x => exact u 0 (by decide)
  | y => exact u 1 (by decide)
  | z => exact u 2 (by decide)

theorem cod_lt (j : V3) (i n : Nat) (h : i < n + 1) : cod j i < 3 * (n + 1) := by
  have u : ∀ r, r < 3 → 3 * i + r < 3 * (n + 1) := fun r hr =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (3 * i)) (Nat.mul_le_mul (Nat.le_refl 3) h)
  cases j with
  | x => exact u 0 (by decide)
  | y => exact u 1 (by decide)
  | z => exact u 2 (by decide)

/-- Every c below 3 (n + 1) is the number of a variable with index at most n. -/
theorem cod_sur (n c : Nat) (h : c < 3 * (n + 1)) : ∃ j i, i < n + 1 ∧ cod j i = c := by
  have s := LibMod.spec 3 c
  have l : LibMod.md 3 c < 3 := LibMod.md_lt (by decide) c
  have i1 : LibMod.dv 3 c < n + 1 := by
    cases Nat.lt_or_ge (LibMod.dv 3 c) (n + 1) with
    | inl q => exact q
    | inr q =>
      have a := Nat.mul_le_mul (Nat.le_refl 3) q
      have b : 3 * LibMod.dv 3 c ≤ c := Nat.le_trans (Nat.le_add_right _ (LibMod.md 3 c)) (Nat.le_of_eq s.symm)
      exact absurd h (Nat.not_lt_of_le (Nat.le_trans a b))
  revert s l
  cases LibMod.md 3 c with
  | zero => exact fun s _ => ⟨.x, _, i1, s.symm⟩
  | succ r => cases r with
    | zero => exact fun s _ => ⟨.y, _, i1, s.symm⟩
    | succ r => cases r with
      | zero => exact fun s _ => ⟨.z, _, i1, s.symm⟩
      | succ r => exact fun _ l => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ l))) (Nat.not_lt_zero r)

/-! ## The operations -/

variable {k : Nat} (hp : Prime1 (k + 1))

/-- The variables as three Witt vectors. -/
def VV (n : Nat) (j : V3) (i : Nat) : (tw hp (3 * (n + 1))).T := vr hp (3 * (n + 1)) (cod j i)

theorem adm_vv (n : Nat) (E : Ex) : Adm (tw hp (3 * (n + 1))).F (Ph (tw hp (3 * (n + 1))).K k E (VV hp n)) :=
  adm_ph _ _ (fun _ _ => sig_vr hp _ _) E

section Op
variable {S : Type} (L : CRing S)

/-- **The Witt vector of the expression E at X.** -/
def opW (E : Ex) (X : V3 → Nat → S) (n : Nat) : S :=
  (evT hp L (asg X) (3 * (n + 1))).f (wc (tw hp (3 * (n + 1))).F (Ph (tw hp (3 * (n + 1))).K k E (VV hp n)) n)

theorem ev_vv (X : V3 → Nat → S) (n : Nat) (j : V3) (i : Nat) (h : i < n + 1) : (evT hp L (asg X) (3 * (n + 1))).f (VV hp n j i) = X j i :=
  (evT_vr hp L (asg X) _ _ (cod_lt j i n h)).trans (asg_cod X j i)

/-- A homomorphism that has the values X on the variables is the evaluation at X. -/
theorem ev_eq (X : V3 → Nat → S) (n : Nat) (α : Hm (tw hp (3 * (n + 1))).K L) (h : ∀ j i, i < n + 1 → α.f (VV hp n j i) = X j i)
    (a : (tw hp (3 * (n + 1))).T) : α.f a = (evT hp L (asg X) (3 * (n + 1))).f a := by
  refine tw_ext hp L _ α _ (fun c hc => ?_) a
  obtain ⟨j, i, hi, e⟩ := cod_sur n c hc
  rw [← e]; exact (h j i hi).trans (ev_vv hp L X n j i hi).symm

/-- The coordinate n depends only on the coordinates up to n. -/
theorem op_ext (E : Ex) (X Y : V3 → Nat → S) (n : Nat) (h : ∀ j i, i < n + 1 → X j i = Y j i) : opW hp L E X n = opW hp L E Y n :=
  ev_eq hp L Y n (evT hp L (asg X) (3 * (n + 1))) (fun j i hi => (ev_vv hp L X n j i hi).trans (h j i hi)) _

/-- **Naturality.** -/
theorem op_nat {R : Type} {K : CRing R} (F : FR k K) (φ : Hm K L) (E : Ex) (X : V3 → Nat → R) (hA : Adm F (Ph K k E X)) (n : Nat) :
    φ.f (wc F (Ph K k E X) n) = opW hp L E (fun j i => φ.f (X j i)) n := by
  let ψ := evT hp K (asg X) (3 * (n + 1))
  let B := tw hp (3 * (n + 1))
  have h1 : ψ.f (wc B.F (Ph B.K k E (VV hp n)) n) = wc F (Ph K k E X) n := by
    refine wc_uniq F hp _ hA (fun i => ψ.f (wc B.F (Ph B.K k E (VV hp n)) i)) n (fun m hm => ?_) n (Nat.lt_succ_self n)
    rw [← hm_ghost ψ, wc_ghost B.F hp _ (adm_vv hp n E) m]
    show ψ.f (evE B.K _ E) = evE K _ E
    rw [evE_hm]
    refine evE_ext K _ _ (fun j => ?_) E
    rw [hm_ghost]
    exact ghost_ext K k _ _ m (fun i hi => ev_vv hp K X n j i (Nat.lt_of_lt_of_le hi hm))
  rw [← h1]
  exact ev_eq hp L (fun j i => φ.f (X j i)) n (hcomp φ ψ) (fun j i hi => congrArg φ.f (ev_vv hp K X n j i hi)) _

/-- **Ring homomorphisms commute with the operations.** -/
theorem op_hm {T : Type} {M : CRing T} (φ : Hm L M) (E : Ex) (X : V3 → Nat → S) (n : Nat) :
    φ.f (opW hp L E X n) = opW hp M E (fun j i => φ.f (X j i)) n :=
  ev_eq hp M (fun j i => φ.f (X j i)) n (hcomp φ (evT hp L (asg X) (3 * (n + 1)))) (fun j i hi => congrArg φ.f (ev_vv hp L X n j i hi)) _

/-- **Composition of operations is substitution.** -/
theorem op_sub (E : Ex) (G : V3 → Ex) (X : V3 → Nat → S) (n : Nat) : opW hp L E (fun j => opW hp L (G j) X) n = opW hp L (sbE G E) X n := by
  let B := tw hp (3 * (n + 1))
  let φ := evT hp L (asg X) (3 * (n + 1))
  let A : V3 → Nat → B.T := fun j => wc B.F (Ph B.K k (G j) (VV hp n))
  have e : ∀ m, Ph B.K k E A m = Ph B.K k (sbE G E) (VV hp n) m := fun m =>
    (evE_ext B.K _ _ (fun j => wc_ghost B.F hp _ (adm_vv hp n (G j)) m) E).trans (evE_sb B.K _ G E).symm
  have hA : Adm B.F (Ph B.K k E A) := fun m => by rw [e m, e (m + 1)]; exact adm_vv hp n (sbE G E) m
  have h1 : wc B.F (Ph B.K k E A) n = wc B.F (Ph B.K k (sbE G E) (VV hp n)) n :=
    wc_uniq B.F hp _ (adm_vv hp n (sbE G E)) _ n (fun m _ => (wc_ghost B.F hp _ hA m).trans (e m)) n (Nat.lt_succ_self n)
  show _ = φ.f _
  rw [← h1, op_nat hp L B.F φ E A hA n]
  refine op_ext hp L E _ _ n (fun j i hi => ?_)
  show opW hp L (G j) X i = φ.f (wc B.F (Ph B.K k (G j) (VV hp n)) i)
  rw [op_nat hp L B.F φ (G j) (VV hp n) (adm_vv hp n (G j)) i]
  exact op_ext hp L (G j) _ _ i (fun j' i' h' => (ev_vv hp L X n j' i' (Nat.lt_of_lt_of_le h' hi)).symm)

/-- **Identities of commutative rings are identities of Witt vectors.** -/
theorem op_id (E E' : Ex) (h : ∀ (R : Type) (K : CRing R) (ρ : V3 → R), evE K ρ E = evE K ρ E') (X : V3 → Nat → S) (n : Nat) :
    opW hp L E X n = opW hp L E' X n := by
  let B := tw hp (3 * (n + 1))
  refine congrArg (evT hp L (asg X) (3 * (n + 1))).f ?_
  exact wc_uniq B.F hp _ (adm_vv hp n E') _ n (fun m _ => (wc_ghost B.F hp _ (adm_vv hp n E) m).trans (h _ B.K _)) n (Nat.lt_succ_self n)

/-- The ghost components of opW. -/
theorem op_ghost (E : Ex) (X : V3 → Nat → S) (n : Nat) : ghost L k (opW hp L E X) n = evE L (fun j => ghost L k (X j) n) E := by
  let B := tw hp (3 * (n + 1))
  let φ := evT hp L (asg X) (3 * (n + 1))
  have e : ∀ i, i < n + 1 → opW hp L E X i = φ.f (wc B.F (Ph B.K k E (VV hp n)) i) := fun i hi => by
    rw [op_nat hp L B.F φ E (VV hp n) (adm_vv hp n E) i]
    exact op_ext hp L E _ _ i (fun j' i' h' => (ev_vv hp L X n j' i' (Nat.lt_of_lt_of_le h' hi)).symm)
  rw [ghost_ext L k _ _ n e, ← hm_ghost φ, wc_ghost B.F hp _ (adm_vv hp n E) n]
  show φ.f (evE B.K _ E) = _
  rw [evE_hm]
  refine evE_ext L _ _ (fun j => ?_) E
  rw [hm_ghost]
  exact ghost_ext L k _ _ n (fun i hi => ev_vv hp L X n j i hi)

theorem op_var (j : V3) (X : V3 → Nat → S) (n : Nat) : opW hp L (.v j) X n = X j n := by
  let B := tw hp (3 * (n + 1))
  refine Eq.trans (congrArg (evT hp L (asg X) (3 * (n + 1))).f ?_) (ev_vv hp L X n j n (Nat.lt_succ_self n))
  exact (wc_uniq B.F hp _ (adm_vv hp n (.v j)) (VV hp n j) n (fun _ _ => rfl) n (Nat.lt_succ_self n)).symm

/-! ## The ring of Witt vectors -/

def pr (a b : Nat → S) : V3 → Nat → S
  | .x => a
  | .y => b
  | .z => b

def wadd (a b : Nat → S) : Nat → S := opW hp L (.add (.v .x) (.v .y)) (pr a b)
def wmul (a b : Nat → S) : Nat → S := opW hp L (.mul (.v .x) (.v .y)) (pr a b)
def wneg (a : Nat → S) : Nat → S := opW hp L (.neg (.v .x)) (pr a a)
def wzero : Nat → S := fun _ => L.zero
def wone : Nat → S := teich L L.one

/-- a is the value of E at X. -/
def Rep (X : V3 → Nat → S) (E : Ex) (a : Nat → S) : Prop := ∀ i, a i = opW hp L E X i

theorem rep_var (X : V3 → Nat → S) (j : V3) : Rep hp L X (.v j) (X j) := fun i => (op_var hp L j X i).symm

def prE (A B : Ex) : V3 → Ex
  | .x => A
  | .y => B
  | .z => B

theorem rep_two (X : V3 → Nat → S) (E A B : Ex) (a b : Nat → S) (ha : Rep hp L X A a) (hb : Rep hp L X B b) :
    Rep hp L X (sbE (prE A B) E) (opW hp L E (pr a b)) := fun i => by
  rw [← op_sub]
  exact op_ext hp L E _ _ i (fun j i' _ => match j with
    | .x => ha i'
    | .y => hb i'
    | .z => hb i')

theorem rep_add {X : V3 → Nat → S} {A B : Ex} {a b : Nat → S} (ha : Rep hp L X A a) (hb : Rep hp L X B b) :
    Rep hp L X (.add A B) (wadd hp L a b) := rep_two hp L X (.add (.v .x) (.v .y)) A B a b ha hb

theorem rep_mul {X : V3 → Nat → S} {A B : Ex} {a b : Nat → S} (ha : Rep hp L X A a) (hb : Rep hp L X B b) :
    Rep hp L X (.mul A B) (wmul hp L a b) := rep_two hp L X (.mul (.v .x) (.v .y)) A B a b ha hb

theorem rep_neg {X : V3 → Nat → S} {A : Ex} {a : Nat → S} (ha : Rep hp L X A a) :
    Rep hp L X (.neg A) (wneg hp L a) := rep_two hp L X (.neg (.v .x)) A A a a ha ha

theorem rep_zero (X : V3 → Nat → S) : Rep hp L X .zero (wzero L) := fun n => by
  let B := tw hp (3 * (n + 1))
  have h : B.K.zero = wc B.F (Ph B.K k .zero (VV hp n)) n :=
    wc_uniq B.F hp _ (adm_vv hp n .zero) (fun _ => B.K.zero) n (fun m _ => LibWittFV.ghost_zero B.K k m) n (Nat.lt_succ_self n)
  show L.zero = (evT hp L (asg X) (3 * (n + 1))).f _
  rw [← h]; exact (evT hp L (asg X) (3 * (n + 1))).zero.symm

theorem rep_one (X : V3 → Nat → S) : Rep hp L X .one (wone L) := fun n => by
  let B := tw hp (3 * (n + 1))
  have h : teich B.K B.K.one n = wc B.F (Ph B.K k .one (VV hp n)) n :=
    wc_uniq B.F hp _ (adm_vv hp n .one) (teich B.K B.K.one) n (fun m _ => LibWittOps.ghost_one B.K k m) n (Nat.lt_succ_self n)
  show teich L L.one n = (evT hp L (asg X) (3 * (n + 1))).f _
  rw [← h]
  cases n with
  | zero => exact (evT hp L (asg X) (3 * (0 + 1))).one.symm
  | succ n => exact (evT hp L (asg X) (3 * (n + 1 + 1))).zero.symm

theorem rep_eq {X : V3 → Nat → S} {A B : Ex} {a b : Nat → S} (ha : Rep hp L X A a) (hb : Rep hp L X B b)
    (h : ∀ (R : Type) (K : CRing R) (ρ : V3 → R), evE K ρ A = evE K ρ B) (i : Nat) : a i = b i :=
  (ha i).trans ((op_id hp L A B h X i).trans (hb i).symm)

def tri (a b c : Nat → S) : V3 → Nat → S
  | .x => a
  | .y => b
  | .z => c

section Laws
variable (a b c : Nat → S)

theorem rx : Rep hp L (tri a b c) (.v .x) a := rep_var hp L (tri a b c) .x
theorem ry : Rep hp L (tri a b c) (.v .y) b := rep_var hp L (tri a b c) .y
theorem rz : Rep hp L (tri a b c) (.v .z) c := rep_var hp L (tri a b c) .z

/-- **(a + b) + c = a + (b + c).** -/
theorem w_add_assoc (i : Nat) : wadd hp L (wadd hp L a b) c i = wadd hp L a (wadd hp L b c) i :=
  rep_eq hp L (rep_add hp L (rep_add hp L (rx hp L a b c) (ry hp L a b c)) (rz hp L a b c))
    (rep_add hp L (rx hp L a b c) (rep_add hp L (ry hp L a b c) (rz hp L a b c))) (fun _ K _ => K.add_assoc _ _ _) i

/-- **a + b = b + a.** -/
theorem w_add_comm (i : Nat) : wadd hp L a b i = wadd hp L b a i :=
  rep_eq hp L (rep_add hp L (rx hp L a b b) (ry hp L a b b)) (rep_add hp L (ry hp L a b b) (rx hp L a b b)) (fun _ K _ => K.add_comm _ _) i

/-- **0 + a = a.** -/
theorem w_zero_add (i : Nat) : wadd hp L (wzero L) a i = a i :=
  rep_eq hp L (rep_add hp L (rep_zero hp L (tri a a a)) (rx hp L a a a)) (rx hp L a a a) (fun _ K _ => K.zero_add _) i

/-- **a + (−a) = 0.** -/
theorem w_add_neg (i : Nat) : wadd hp L a (wneg hp L a) i = wzero L i :=
  rep_eq hp L (rep_add hp L (rx hp L a a a) (rep_neg hp L (rx hp L a a a))) (rep_zero hp L (tri a a a)) (fun _ K _ => K.add_neg _) i

/-- **(a b) c = a (b c).** -/
theorem w_mul_assoc (i : Nat) : wmul hp L (wmul hp L a b) c i = wmul hp L a (wmul hp L b c) i :=
  rep_eq hp L (rep_mul hp L (rep_mul hp L (rx hp L a b c) (ry hp L a b c)) (rz hp L a b c))
    (rep_mul hp L (rx hp L a b c) (rep_mul hp L (ry hp L a b c) (rz hp L a b c))) (fun _ K _ => K.mul_assoc _ _ _) i

/-- **a b = b a.** -/
theorem w_mul_comm (i : Nat) : wmul hp L a b i = wmul hp L b a i :=
  rep_eq hp L (rep_mul hp L (rx hp L a b b) (ry hp L a b b)) (rep_mul hp L (ry hp L a b b) (rx hp L a b b)) (fun _ K _ => K.mul_comm _ _) i

/-- **1 a = a.** -/
theorem w_one_mul (i : Nat) : wmul hp L (wone L) a i = a i :=
  rep_eq hp L (rep_mul hp L (rep_one hp L (tri a a a)) (rx hp L a a a)) (rx hp L a a a) (fun _ K _ => K.one_mul _) i

/-- **a (b + c) = a b + a c.** -/
theorem w_distrib (i : Nat) : wmul hp L a (wadd hp L b c) i = wadd hp L (wmul hp L a b) (wmul hp L a c) i :=
  rep_eq hp L (rep_mul hp L (rx hp L a b c) (rep_add hp L (ry hp L a b c) (rz hp L a b c)))
    (rep_add hp L (rep_mul hp L (rx hp L a b c) (ry hp L a b c)) (rep_mul hp L (rx hp L a b c) (rz hp L a b c))) (fun _ K _ => K.distrib _ _ _) i

theorem wghost_add (n : Nat) : ghost L k (wadd hp L a b) n = L.add (ghost L k a n) (ghost L k b n) := op_ghost hp L _ _ n

theorem wghost_mul (n : Nat) : ghost L k (wmul hp L a b) n = L.mul (ghost L k a n) (ghost L k b n) := op_ghost hp L _ _ n

/-- The operations respect equality of coordinates. -/
theorem wadd_congr (a' b' : Nat → S) (ha : ∀ i, a i = a' i) (hb : ∀ i, b i = b' i) (i : Nat) : wadd hp L a b i = wadd hp L a' b' i :=
  op_ext hp L _ _ _ i (fun j i' _ => match j with
    | .x => ha i'
    | .y => hb i'
    | .z => hb i')

theorem wmul_congr (a' b' : Nat → S) (ha : ∀ i, a i = a' i) (hb : ∀ i, b i = b' i) (i : Nat) : wmul hp L a b i = wmul hp L a' b' i :=
  op_ext hp L _ _ _ i (fun j i' _ => match j with
    | .x => ha i'
    | .y => hb i'
    | .z => hb i')

end Laws
end Op
end LibWittAny

#print axioms LibWittAny.asg_cod
#print axioms LibWittAny.cod_lt
#print axioms LibWittAny.cod_sur
#print axioms LibWittAny.adm_vv
#print axioms LibWittAny.ev_vv
#print axioms LibWittAny.ev_eq
#print axioms LibWittAny.op_ext
#print axioms LibWittAny.op_nat
#print axioms LibWittAny.op_hm
#print axioms LibWittAny.op_sub
#print axioms LibWittAny.op_id
#print axioms LibWittAny.op_ghost
#print axioms LibWittAny.op_var
#print axioms LibWittAny.rep_var
#print axioms LibWittAny.rep_two
#print axioms LibWittAny.rep_add
#print axioms LibWittAny.rep_mul
#print axioms LibWittAny.rep_neg
#print axioms LibWittAny.rep_zero
#print axioms LibWittAny.rep_one
#print axioms LibWittAny.rep_eq
#print axioms LibWittAny.rx
#print axioms LibWittAny.ry
#print axioms LibWittAny.rz
#print axioms LibWittAny.w_add_assoc
#print axioms LibWittAny.w_add_comm
#print axioms LibWittAny.w_zero_add
#print axioms LibWittAny.w_add_neg
#print axioms LibWittAny.w_mul_assoc
#print axioms LibWittAny.w_mul_comm
#print axioms LibWittAny.w_one_mul
#print axioms LibWittAny.w_distrib
#print axioms LibWittAny.wghost_add
#print axioms LibWittAny.wghost_mul
#print axioms LibWittAny.wadd_congr
#print axioms LibWittAny.wmul_congr
