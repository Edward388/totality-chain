/-
  T333 piece Mot105. found/Mot105 -- the weak Nullstellensatz in any number of variables
  (weak_null): over an algebraically closed field F (closedness a hypothesis), if polynomials
  P_1, ..., P_s in F[x_1, ..., x_k] have no common zero in F^k, then 1 lies in the ideal they
  generate.

  Induction on k. For k = 0 some P_i is a nonzero constant. For k + 1, pick a nonzero f among the
  P_i; Mot99 gives a direction with Etop (1 :: c) f D /= 0, and after sigma_c (Mot101) f has the
  nonzero constant e as x^D coefficient (Mot102). If D = 0, sigma_c f is the constant e, a unit.
  Otherwise cut sigma_c f to length D + 1 and pad every sigma_c P_i to one common length; the
  sigma_c P_i have no common zero, so Mot104 wn_step (with WN(k)) puts 1 in their ideal, and
  sigma_(-c) carries this back to the P_i.
    * bnd; in_mem, find_nzT, bnd_ge, neg_twice, back_map, ev_fit, wn_zero, wn_succ, weak_null.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot104

namespace Found.Mot105

open DetChain (CRing neg_neg')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext)
open Found.Mot60 (mk mk_eq mk_val polRing)
open Found.Mot86 (InI in_head in_tail in_mul)
open Found.Mot88 (tow evT)
open Found.Mot89 (isZ_exact)
open Found.Mot90 (cT map_comp map_pt)
open Found.Mot95 (map_mem)
open Found.Mot97 (ev_gen)
open Found.Mot99 (norm_one)
open Found.Mot101 (sig ev_sig sig_inv)
open Found.Mot102 (lead_sig)
open Found.Mot103 (in_map in_sub' fitL fit_len fit_ext)
open Found.Mot104 (NoZ mem_mapf' wn_step)

theorem in_mem {R : Type} (K : CRing R) (p : R) : forall gens : List R, p ∈ gens -> InI K gens p
  | _ :: _, List.Mem.head _ => in_head K _ _
  | _ :: gs, List.Mem.tail _ h => in_tail K _ _ _ (in_mem K p gs h)

def bnd {A : Type} : List (List A) -> Nat
  | [] => 0
  | x :: xs => x.length + bnd xs

theorem bnd_ge {A : Type} (x : List A) : forall xs : List (List A), x ∈ xs -> x.length <= bnd xs
  | _ :: _, List.Mem.head _ => Nat.le_add_right _ _
  | y :: ys, List.Mem.tail _ h => Nat.le_trans (bnd_ge x ys h) (Nat.le_add_left _ y.length)

theorem neg_twice {R : Type} (K : CRing R) : forall c : List R, (c.map K.neg).map K.neg = c
  | [] => rfl
  | a :: c => show K.neg (K.neg a) :: (c.map K.neg).map K.neg = a :: c from
    congr (congrArg List.cons (neg_neg' K a)) (neg_twice K c)

section
variable {R : Type} (F : Fld R)

theorem find_nzT (r : Nat) : forall l : List (tow F r).T,
    (forall p, p ∈ l -> p = (tow F r).K.zero) \/ Exists fun p => p ∈ l /\ (p = (tow F r).K.zero -> False)
  | [] => Or.inl (fun _ h => nomatch h)
  | p :: l =>
    match e : (tow F r).Z.isZ p, find_nzT r l with
    | false, _ => Or.inr ⟨p, List.Mem.head _, isZ_exact F r p e⟩
    | true, Or.inr ⟨q, hq, hq0⟩ => Or.inr ⟨q, List.Mem.tail _ hq, hq0⟩
    | true, Or.inl h => Or.inl (fun x hx => match x, hx with
      | _, List.Mem.head _ => (tow F r).Z.sound p e
      | x, List.Mem.tail _ hx' => h x hx')

theorem ev_fit (k : Nat) (a : R) (b : List R) (x : List (tow F k).T) (q : (tow F (k + 1)).T) (h : Ext (tow F k).K x q.1) :
    evalU F.toCRing a (x.map (evT F k b).f) = (evT F (k + 1) (a :: b)).f q :=
  (Found.Mot69.ev_ext F.toCRing a _ _ (Found.Mot63.map_congr (tow F k).K F.toCRing (evT F k b) _ _ h)).trans
    (ev_gen F k (a :: b) q).symm

theorem wn_zero (Ps : List (tow F 0).T) (noz : NoZ F 0 Ps) : InI (tow F 0).K Ps (tow F 0).K.one := by
  cases find_nzT F 0 Ps with
  | inl h => exact False.elim (noz [] h)
  | inr h =>
    have ⟨p, hp, hp0⟩ := h
    have e : F.one = F.mul (F.inv p) p := (F.mul_inv p hp0).symm.trans (F.mul_comm _ _)
    exact (congrArg (InI F.toCRing Ps) e).mpr (in_mul F.toCRing Ps _ p (in_mem F.toCRing p Ps hp))

/-- Moving the ideal back along sigma_(-c). -/
theorem back_map (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (c : List R) (Ps : List (tow F (k + 1)).T)
    (h : InI (tow F (k + 1)).K (Ps.map (sig F k c).f) (tow F (k + 1)).K.one) : InI (tow F (k + 1)).K Ps (tow F (k + 1)).K.one := by
  have t := in_map (tow F (k + 1)).K (tow F (k + 1)).K (sig F k (c.map F.neg)) _ _ h
  rw [(sig F k (c.map F.neg)).one, map_comp] at t
  have e : forall p, (sig F k (c.map F.neg)).f ((sig F k c).f p) = p := fun p => by
    have s := sig_inv F closed k (c.map F.neg) p
    rw [neg_twice F.toCRing c] at s
    exact s
  rw [map_pt _ (fun a => a) e] at t
  rw [<- Found.Mot99.scl_inv.map_id' Ps]
  exact t

theorem wn_succ (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (WNk : forall Ps : List (tow F k).T, NoZ F k Ps -> InI (tow F k).K Ps (tow F k).K.one)
    (Ps : List (tow F (k + 1)).T) (noz : NoZ F (k + 1) Ps) : InI (tow F (k + 1)).K Ps (tow F (k + 1)).K.one := by
  cases find_nzT F (k + 1) Ps with
  | inl h => exact False.elim (noz [] (fun p hp => by rw [h p hp]; exact (evT F (k + 1) []).zero))
  | inr h =>
    have ⟨f, hfP, hf0⟩ := h
    have ⟨D, c, hd, he⟩ := norm_one F closed k f hf0
    have ⟨hhi, hlead⟩ := lead_sig F closed k c f D hd
    apply back_map F closed k c Ps
    let Qs := Ps.map (sig F k c).f
    let sf := (sig F k c).f f
    have sfQ : sf ∈ Qs := mem_mapf' _ f Ps hfP
    have qnoz : forall (a : R) (b : List R), (forall q, q ∈ Qs -> (evT F (k + 1) (a :: b)).f q = F.zero) -> False :=
      fun a b hz => noz _ (fun p hp => (ev_sig F k c a b p).symm.trans (hz _ (mem_mapf' _ p Ps hp)))
    have gen : forall x, (Exists fun q => q ∈ Qs /\ Ext (tow F k).K x q.1) -> InI (tow F (k + 1)).K Qs (mk (tow F k).K (tow F k).Z x) :=
      fun x ⟨q, hq, hx⟩ =>
        have e : mk (tow F k).K (tow F k).Z x = q := (mk_eq (tow F k).K (tow F k).Z x q.1 hx).trans (mk_val (tow F k).K (tow F k).Z q)
        (congrArg (InI (tow F (k + 1)).K Qs) e).mpr (in_mem _ q Qs hq)
    cases D with
    | zero =>
      have ex : Ext (tow F k).K sf.1 [(cT F k).f (Found.Mot95.Etop F (k + 1) (F.one :: c) f 0)] := fun j => by
        cases j with
        | zero => exact hlead
        | succ j => exact hhi (j + 1) (Nat.succ_pos j)
      have esf : sf = (cT F (k + 1)).f (Found.Mot95.Etop F (k + 1) (F.one :: c) f 0) :=
        (mk_val _ _ sf).symm.trans (mk_eq _ _ _ _ ex)
      let e := Found.Mot95.Etop F (k + 1) (F.one :: c) f 0
      have e1 : (tow F (k + 1)).K.one = (tow F (k + 1)).K.mul ((cT F (k + 1)).f (F.inv e)) sf := by
        rw [esf, <- (cT F (k + 1)).mul, F.mul_comm, F.mul_inv e he, (cT F (k + 1)).one]
      rw [e1]
      exact in_mul _ Qs _ sf (in_mem _ sf Qs sfQ)
    | succ m =>
      let n := bnd (Qs.map (fun q => q.1))
      let pad := fun q : (tow F (k + 1)).T => fitL (tow F k).K (n + 1) q.1
      have padE : forall q, q ∈ Qs -> Ext (tow F k).K (pad q) q.1 := fun q hq =>
        fit_ext (tow F k).K (n + 1) q.1 (fun j hj => Found.Mot69.coef_len' (tow F k).K q.1 j
          (Nat.le_trans (bnd_ge _ _ (mem_mapf' (fun q => q.1) q Qs hq)) (Nat.le_of_succ_le hj)))
      let g := fitL (tow F k).K (m + 2) sf.1
      have gE : Ext (tow F k).K g sf.1 := fit_ext (tow F k).K (m + 2) sf.1 (fun j hj => hhi j hj)
      have glead : coef (tow F k).K g (m + 1) = (cT F k).f (Found.Mot95.Etop F (k + 1) (F.one :: c) f (m + 1)) :=
        (gE (m + 1)).trans hlead
      have W := wn_step F closed k WNk g (pad sf) (Qs.map pad) n m (fit_len _ _ _) _ he glead (fit_len _ _ _)
        (fun x hx => map_mem pad (fun x => x.length = n + 1) (fun _ => True) (fun q _ => fit_len _ _ _) Qs
          (fun _ _ => trivial) x hx)
        (fun a b _ hz => qnoz a b (fun q hq => (ev_fit F k a b (pad q) q (padE q hq)).symm.trans
          (hz (pad q) (List.Mem.tail _ (mem_mapf' pad q Qs hq)))))
      have padQ : forall x, x ∈ Qs.map pad -> Exists fun q => q ∈ Qs /\ Ext (tow F k).K x q.1 :=
        map_mem pad (fun x => Exists fun q => q ∈ Qs /\ Ext (tow F k).K x q.1) (fun q => q ∈ Qs)
          (fun q hq => ⟨q, hq, padE q hq⟩) Qs (fun _ h => h)
      have allQ : forall x, x ∈ pad sf :: Qs.map pad -> Exists fun q => q ∈ Qs /\ Ext (tow F k).K x q.1 :=
        fun x hx => match x, hx with
          | _, List.Mem.head _ => ⟨sf, sfQ, padE sf sfQ⟩
          | x, List.Mem.tail _ h => padQ x h
      refine in_sub' _ _ _ _ (fun y hy => ?_) W
      cases hy with
      | head => exact gen g ⟨sf, sfQ, gE⟩
      | tail _ hy' =>
        exact map_mem (mk (tow F k).K (tow F k).Z) (fun y => InI (tow F (k + 1)).K Qs y)
          (fun x => Exists fun q => q ∈ Qs /\ Ext (tow F k).K x q.1) gen (pad sf :: Qs.map pad) allQ y hy'

/-- The weak Nullstellensatz: no common zero in F^k means 1 is in the ideal. -/
theorem weak_null (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero) :
    forall (k : Nat) (Ps : List (tow F k).T), NoZ F k Ps -> InI (tow F k).K Ps (tow F k).K.one
  | 0 => wn_zero F
  | k + 1 => wn_succ F closed k (weak_null closed k)

end

end Found.Mot105

#print axioms Found.Mot105.in_mem
#print axioms Found.Mot105.bnd_ge
#print axioms Found.Mot105.neg_twice
#print axioms Found.Mot105.find_nzT
#print axioms Found.Mot105.ev_fit
#print axioms Found.Mot105.wn_zero
#print axioms Found.Mot105.back_map
#print axioms Found.Mot105.wn_succ
#print axioms Found.Mot105.weak_null
