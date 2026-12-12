/-
  T330 piece 144. found/Pnp144 -- counting the free pigeons and holes of a restriction
  (proof complexity ladder, step 3: counting restrictions).

  For a sequence rho over pigeons 0..N: mB marks matched pigeons, msz counts them, injB tests
  injectivity, freeH marks the holes below N not used, and inR N l rho says rho is an injective
  restriction with l pairs. Proved:
    * cnt_compl: marked plus unmarked positions;
    * allI_ext, anyI_ext, inR_ext: the tests only look below N + 1;
    * injB_inj: the Bool test gives InjR;
    * len_filt_rng, dist_mapL: list counting;
    * free_pig, free_hole_le: with l + m = N, an injective restriction with l pairs has m + 1
      free pigeons and at most m free holes;
    * exists_agree: every function with values below c agrees below n with a member of allSeq c n;
    * cntI_drop: switching one marked position off lowers the count by one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp143

namespace Found.Pnp144

open Found.Pnp65 (bv cntI anyI anyI_true anyI_false)
open Found.Pnp90 (allI allI_true allI_of)
open Found.Pnp96 (anyI_ex)
open Found.Pnp115 (lsum mem_cons_cases beq_eq beq_self lt_succ_cases)
open Found.Pnp119 (mem_cm_of)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp123 (Dist)
open Found.Pnp124 (allSeq rng mem_rng mem_rng_of rng_dist extF extF_at extF_lt len_mapL)
open Found.Pnp125 (blt_of_lt lt_of_blt)
open Found.Pnp126 (pigeon)
open Found.Pnp127 (mem_mapL_inv)
open Found.Pnp133 (ne_of_beq_false)
open Found.Pnp139 (bsel)
open Found.Pnp140 (beq_ne)
open Found.Pnp141 (filt mem_filt filt_mem dist_filt)
open Found.Pnp142 (and_l and_r)
open Found.Pnp143 (InjR)

def mB (N : Nat) (rho : Nat -> Nat) (i : Nat) : Bool := Nat.blt (rho i) N
def msz (N : Nat) (rho : Nat -> Nat) : Nat := cntI (mB N rho) (N + 1)
def injB (N : Nat) (rho : Nat -> Nat) : Bool :=
  allI (fun i => allI (fun i' => !(mB N rho i && Nat.beq (rho i) (rho i') && !(Nat.beq i i'))) (N + 1)) (N + 1)
def freeH (N : Nat) (rho : Nat -> Nat) (j : Nat) : Bool := !(anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1))
def inR (N l : Nat) (rho : Nat -> Nat) : Bool := injB N rho && Nat.beq (msz N rho) l

theorem cnt_compl (g : Nat -> Bool) : forall n, cntI g n + cntI (fun i => !(g i)) n = n
  | 0 => rfl
  | n + 1 => by
    show (cntI g n + bv (g n)) + (cntI (fun i => !(g i)) n + bv (!(g n))) = n + 1
    have ih := cnt_compl g n
    cases g n with
    | true =>
      show (cntI g n + 1) + (cntI (fun i => !(g i)) n + 0) = n + 1
      exact (Nat.add_right_comm _ _ _).trans (congrArg (· + 1) ih)
    | false =>
      show (cntI g n + 0) + (cntI (fun i => !(g i)) n + 1) = n + 1
      exact (Nat.add_assoc _ _ _).symm.trans (congrArg (· + 1) ih)

theorem allI_ext (g g' : Nat -> Bool) : forall k, (forall x, x < k -> g x = g' x) -> allI g k = allI g' k
  | 0, _ => rfl
  | k + 1, h => by
    show (allI g k && g k) = (allI g' k && g' k)
    rw [allI_ext g g' k (fun x hx => h x (Nat.lt_succ_of_lt hx)), h k (Nat.lt_succ_self k)]

theorem anyI_ext (g g' : Nat -> Bool) : forall k, (forall x, x < k -> g x = g' x) -> anyI g k = anyI g' k
  | 0, _ => rfl
  | k + 1, h => by
    show (anyI g k || g k) = (anyI g' k || g' k)
    rw [anyI_ext g g' k (fun x hx => h x (Nat.lt_succ_of_lt hx)), h k (Nat.lt_succ_self k)]

theorem inR_ext (N l : Nat) (f g : Nat -> Nat) (h : forall x, x < N + 1 -> f x = g x) : inR N l f = inR N l g := by
  have e1 : injB N f = injB N g := allI_ext _ _ (N + 1) (fun i hi =>
    allI_ext _ _ (N + 1) (fun i' hi' => by
      show (!(Nat.blt (f i) N && Nat.beq (f i) (f i') && !(Nat.beq i i'))) =
        (!(Nat.blt (g i) N && Nat.beq (g i) (g i') && !(Nat.beq i i')))
      rw [h i hi, h i' hi']))
  have e2 : msz N f = msz N g := Found.Pnp94.cntI_agree _ _ (N + 1) (fun j hj => by
    show Nat.blt (f j) N = Nat.blt (g j) N
    rw [h j hj])
  show (injB N f && Nat.beq (msz N f) l) = (injB N g && Nat.beq (msz N g) l)
  rw [e1, e2]

theorem injB_inj (N : Nat) (rho : Nat -> Nat) (h : injB N rho = true) : InjR N rho := by
  intro i i' hi hi' hm he
  have t := allI_true _ (N + 1) (allI_true _ (N + 1) h i hi) i' hi'
  have t' : (!(Nat.blt (rho i) N && Nat.beq (rho i) (rho i') && !(Nat.beq i i'))) = true := t
  rw [blt_of_lt _ _ hm, he, beq_self] at t'
  cases e : Nat.beq i i' with
  | true => exact beq_eq _ _ e
  | false => rw [e] at t'; exact Bool.noConfusion t'

theorem len_filt_rng (g : Nat -> Bool) : forall n, (filt g (rng n)).length = cntI g n
  | 0 => rfl
  | n + 1 => by
    show (bsel (g n) (n :: filt g (rng n)) (filt g (rng n))).length = cntI g n + bv (g n)
    cases g n with
    | true => exact congrArg (· + 1) (len_filt_rng g n)
    | false => exact len_filt_rng g n

theorem dist_mapL (f : Nat -> Nat) : forall L : List Nat, Dist L ->
    (forall a b, a ∈ L -> b ∈ L -> f a = f b -> a = b) -> Dist (mapL f L)
  | [], _, _ => True.intro
  | a :: L, hd, hi => by
    refine And.intro (fun y hy e => ?_) (dist_mapL f L hd.2 (fun x y hx hy => hi x y (List.Mem.tail a hx) (List.Mem.tail a hy)))
    cases mem_mapL_inv f y L hy with
    | intro b hb =>
      have q := hi a b (List.Mem.head L) (List.Mem.tail a hb.1) (e.trans hb.2)
      rw [q] at hd
      exact hd.1 b hb.1 rfl

/-- With l + m = N, an injective restriction with l pairs has m + 1 free pigeons. -/
theorem free_pig (N l m : Nat) (hlm : l + m = N) (rho : Nat -> Nat) (h : inR N l rho = true) :
    cntI (fun i => !(mB N rho i)) (N + 1) = m + 1 := by
  have hl : msz N rho = l := beq_eq _ _ (and_r h)
  have c := cnt_compl (mB N rho) (N + 1)
  have c' : l + cntI (fun i => !(mB N rho i)) (N + 1) = l + (m + 1) :=
    (congrArg (· + cntI (fun i => !(mB N rho i)) (N + 1)) hl.symm).trans (c.trans (congrArg (· + 1) hlm.symm))
  exact Found.Pnp101.add_cancel_l_eq c'

/-- With l + m = N, an injective restriction with l pairs leaves at most m holes free. -/
theorem free_hole_le (N l m : Nat) (hlm : l + m = N) (rho : Nat -> Nat) (h : inR N l rho = true) :
    cntI (freeH N rho) N <= m := by
  have hl : msz N rho = l := beq_eq _ _ (and_r h)
  have hinj := injB_inj N rho (and_l h)
  let L := filt (mB N rho) (rng (N + 1))
  have dL : Dist L := dist_filt _ _ (rng_dist (N + 1))
  have T_len : (mapL rho L).length = l := by rw [len_mapL, len_filt_rng]; exact hl
  have T_dist : Dist (mapL rho L) := dist_mapL rho L dL (fun a b ha hb e =>
    hinj a b (mem_rng _ _ (mem_filt _ a _ ha).1) (mem_rng _ _ (mem_filt _ b _ hb).1)
      (lt_of_blt _ _ (mem_filt _ a _ ha).2) e)
  have used : l <= cntI (fun j => !(freeH N rho j)) N := by
    rw [<- T_len]
    refine pigeon _ N _ T_dist (fun v hv => ?_)
    cases mem_mapL_inv rho v L hv with
    | intro a ha =>
      have fa := mem_filt _ a _ ha.1
      have av : rho a < N := lt_of_blt _ _ fa.2
      refine And.intro (ha.2 ▸ av) ?_
      show (!(!(anyI (fun i => mB N rho i && Nat.beq (rho i) v) (N + 1)))) = true
      rw [Found.Pnp132.not_not]
      refine anyI_true _ a ?_ (N + 1) (mem_rng _ _ fa.1)
      show (mB N rho a && Nat.beq (rho a) v) = true
      rw [fa.2, <- ha.2, beq_self]
      try rfl
  have c := cnt_compl (freeH N rho) N
  have c2 : cntI (freeH N rho) N + l <= m + l := by
    refine Nat.le_trans (Nat.add_le_add_left used _) (Nat.le_of_eq ?_)
    rw [c, <- hlm, Nat.add_comm]
  exact Found.Pnp99.add_cancel_r' l c2

/-- Every function with values below c agrees below n with a member of allSeq c n. -/
theorem exists_agree (c : Nat) (g : Nat -> Nat) : forall n, (forall x, x < n -> g x < c) ->
    Exists fun f => f ∈ allSeq c n /\ forall x, x < n -> f x = g x
  | 0, _ => Exists.intro (fun _ => 0) (And.intro (List.Mem.head []) (fun x hx => absurd hx (Nat.not_lt_zero x)))
  | n + 1, h => by
    cases exists_agree c g n (fun x hx => h x (Nat.lt_succ_of_lt hx)) with
    | intro f hf =>
      refine Exists.intro (extF f n (g n)) (And.intro ?_ (fun x hx => ?_))
      · exact mem_cm_of _ _ f (mem_mapL (fun v => extF f n v) (g n) (rng c) (mem_rng_of c (g n) (h n (Nat.lt_succ_self n))))
          (allSeq c n) hf.1
      · cases lt_succ_cases hx with
        | inl l => rw [extF_lt f n (g n) x l]; exact hf.2 x l
        | inr e => rw [e, extF_at]

/-- Switching one marked position off lowers the count by one. -/
theorem cntI_drop (g g' : Nat -> Bool) (i : Nat) (hg : g i = true) (hg' : g' i = false)
    (ho : forall x, Not (x = i) -> g x = g' x) : forall n, i < n -> cntI g n = cntI g' n + 1
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show cntI g n + bv (g n) = (cntI g' n + bv (g' n)) + 1
    cases lt_succ_cases h with
    | inl l =>
      have ne : Not (n = i) := fun e => Nat.lt_irrefl n (e ▸ l)
      rw [cntI_drop g g' i hg hg' ho n l, ho n ne, Nat.add_right_comm]
    | inr e =>
      rw [e] at hg hg'
      rw [hg, hg', Found.Pnp94.cntI_agree g g' n (fun x hx => ho x (fun q => Nat.lt_irrefl n (by rw [q, e] at hx; exact hx)))]
      try rfl

end Found.Pnp144

#print axioms Found.Pnp144.cnt_compl
#print axioms Found.Pnp144.allI_ext
#print axioms Found.Pnp144.anyI_ext
#print axioms Found.Pnp144.inR_ext
#print axioms Found.Pnp144.injB_inj
#print axioms Found.Pnp144.len_filt_rng
#print axioms Found.Pnp144.dist_mapL
#print axioms Found.Pnp144.free_pig
#print axioms Found.Pnp144.free_hole_le
#print axioms Found.Pnp144.exists_agree
#print axioms Found.Pnp144.cntI_drop
