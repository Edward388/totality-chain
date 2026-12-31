/-
  T330 piece 3254. found/Pnp3254 -- H67 route (i), UniSeed step U2: the uniform seed finder.
  The step sstep extends the found prefix u of enc x u by one bit: false when u ++ [false] still extends to a string
  of length m x passing G (the prefix language preL of Pnp3253), true otherwise. Starting from enc x [] and running
  m x steps keeps the prefix extendable (iter_ok), so the result u has length m x and passes G whenever some string of
  length m x does (find_ok). Under NPinP the prefix test is a test (np_preL), so the whole search is one program
  (cf_find).
    * add_cancel0, nil_of_len0, sstep, sstep_enc, iter_form, step_ok, iter_ok, final_ok, findS, find_ok, cf_sstep,
      cf_find.
  CIC dependence: none.
-/
import found.Pnp3253
namespace Found.Pnp3254
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp267 (T)
open Found.Pnp1010 (BF)
open Found.Pnp261 (fET cf_fET fET_enc)
open Found.Pnp2181 (sET cf_sET sET_enc)
open Found.Pnp3253 (preL preL_iff np_preL len_app)

theorem add_cancel0 : forall a b : Nat, a + b = a -> b = 0
  | 0, b, h => (Nat.zero_add b).symm.trans h
  | a + 1, b, h => add_cancel0 a b (Nat.succ.inj ((Nat.succ_add a b).symm.trans h))

theorem nil_of_len0 : forall v : List Bool, v.length = 0 -> v = []
  | [], _ => rfl
  | _ :: _, h => Nat.noConfusion h

section
variable (G : List Bool -> Bool) (m : List Bool -> Nat)

/-- one step of the search: add false when it still extends, else true. -/
def sstep (s : List Bool) : List Bool :=
  enc (fET s) (sET s ++ [!(preL G m (enc (fET s) (sET s ++ [false])))])

theorem sstep_enc (x u : List Bool) :
    sstep G m (enc x u) = enc x (u ++ [!(preL G m (enc x (u ++ [false])))]) := by
  show enc (fET (enc x u)) (sET (enc x u) ++ [!(preL G m (enc (fET (enc x u)) (sET (enc x u) ++ [false])))]) = _
  rw [fET_enc, sET_enc]

theorem iter_form (x : List Bool) : forall (i : Nat) (u : List Bool),
    Exists fun w : List Bool => iterL (sstep G m) i (enc x u) = enc x (u ++ w) /\ w.length = i
  | 0, u => ⟨[], (congrArg (enc x) (Found.Owf125.app_nil' u)).symm, rfl⟩
  | i + 1, u => by
    have ⟨w, hw, hl⟩ := iter_form x i (u ++ [!(preL G m (enc x (u ++ [false])))])
    refine ⟨[!(preL G m (enc x (u ++ [false])))] ++ w, ?_, congrArg Nat.succ hl⟩
    show iterL (sstep G m) i (sstep G m (enc x u)) = _
    rw [sstep_enc, hw, Found.Owf140.app_assoc']

/-- one step keeps the prefix extendable while it is shorter than m x. -/
theorem step_ok (x u : List Bool) (h : preL G m (enc x u) = true) (hl : u.length + 1 <= m x) :
    preL G m (enc x (u ++ [!(preL G m (enc x (u ++ [false])))])) = true := by
  cases hb : preL G m (enc x (u ++ [false])) with
  | true => exact hb
  | false =>
    have ⟨v, hv, hg⟩ := (preL_iff G m x u).mp h
    cases v with
    | nil =>
      rw [Found.Owf125.app_nil'] at hv
      exact absurd (hv ▸ hl) (Nat.not_succ_le_self _)
    | cons c v' =>
      cases c with
      | false =>
        have hp : preL G m (enc x (u ++ [false])) = true := (preL_iff G m x (u ++ [false])).mpr
          ⟨v', (congrArg List.length (Found.Owf140.app_assoc' u [false] v')).trans hv,
            (congrArg (fun s => G (enc x s)) (Found.Owf140.app_assoc' u [false] v')).trans hg⟩
        exact absurd (hb.symm.trans hp) (fun e => Bool.noConfusion e)
      | true =>
        exact (preL_iff G m x (u ++ [true])).mpr
          ⟨v', (congrArg List.length (Found.Owf140.app_assoc' u [true] v')).trans hv,
            (congrArg (fun s => G (enc x s)) (Found.Owf140.app_assoc' u [true] v')).trans hg⟩

theorem iter_ok (x : List Bool) : forall (i : Nat) (u : List Bool), preL G m (enc x u) = true -> u.length + i <= m x ->
    Exists fun u' : List Bool => iterL (sstep G m) i (enc x u) = enc x u' /\ u'.length = u.length + i /\
      preL G m (enc x u') = true
  | 0, u, h, _ => ⟨u, rfl, rfl, h⟩
  | i + 1, u, h, hl => by
    have hl1 : u.length + 1 <= m x := Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le i)) _) hl
    have h1 := step_ok G m x u h hl1
    have hl2 : (u ++ [!(preL G m (enc x (u ++ [false])))]).length + i <= m x := by
      rw [len_app]
      exact Nat.le_trans (Nat.le_of_eq (Nat.succ_add u.length i)) hl
    have ⟨u', hu, hlen, hp⟩ := iter_ok x i _ h1 hl2
    refine ⟨u', ?_, ?_, hp⟩
    · show iterL (sstep G m) i (sstep G m (enc x u)) = _
      rw [sstep_enc]
      exact hu
    · rw [hlen, len_app]
      exact Nat.succ_add u.length i

theorem final_ok (x u : List Bool) (h : preL G m (enc x u) = true) (hl : u.length = m x) : G (enc x u) = true := by
  have ⟨v, hv, hg⟩ := (preL_iff G m x u).mp h
  have h0 : v.length = 0 := add_cancel0 u.length v.length ((len_app u v).symm.trans (hv.trans hl.symm))
  rw [nil_of_len0 v h0, Found.Owf125.app_nil'] at hg
  exact hg

/-- the found seed. -/
def findS (x : List Bool) : List Bool := sET (iterL (sstep G m) (m x) (enc x []))

/-- **the search finds a seed of length m x passing G whenever one exists.** -/
theorem find_ok (x : List Bool) (hex : Exists fun s : List Bool => s.length = m x /\ G (enc x s) = true) :
    (findS G m x).length = m x /\ G (enc x (findS G m x)) = true := by
  have ⟨s, hs, hg⟩ := hex
  have h0 : preL G m (enc x []) = true := (preL_iff G m x []).mpr ⟨s, hs, hg⟩
  have ⟨u', hu, hlen, hp⟩ := iter_ok G m x (m x) [] h0 (Nat.le_of_eq (Nat.zero_add (m x)))
  have hl : u'.length = m x := hlen.trans (Nat.zero_add (m x))
  have hf : findS G m x = u' := by
    show sET (iterL (sstep G m) (m x) (enc x [])) = u'
    rw [hu, sET_enc]
  rw [hf]
  exact ⟨hl, final_ok G m x u' hp hl⟩

/-- **under NPinP one search step is one program.** -/
theorem cf_sstep (hp : Found.Pnp3035.NPinP) (hG : BF T G) (cm : CompF T (fun x => tr (m x))) (B : PE)
    (hm : forall w : List Bool, m (fET w) <= pe B w.length) : CompF T (sstep G m) := by
  have ⟨D, e, hD⟩ := hp (preL G m) (np_preL G m hG cm B hm)
  have cF : CompF T (fun s => sET s ++ [false]) := Found.Owf274.cf_app2 T sET _ cf_sET (Found.Pnp266.cf_false T)
  have cH : CompF T (fun s => enc (fET s) (sET s ++ [false])) := Found.Owf274.cf_cons2 T fET _ cf_fET cF
  have cP : BF T (fun s => preL G m (enc (fET s) (sET s ++ [false]))) := Found.Pnp1062.bf_dec (preL G m) D e hD _ cH
  have cN : BF T (fun s => !(preL G m (enc (fET s) (sET s ++ [false])))) := Found.Pnp1010.bf_not T _ cP
  exact Found.Owf274.cf_cons2 T fET _ cf_fET (Found.Owf274.cf_app2 T sET _ cf_sET cN)

/-- **under NPinP the seed finder is one program.** -/
theorem cf_find (hp : Found.Pnp3035.NPinP) (hG : BF T G) (cm : CompF T (fun x => tr (m x))) (B : PE)
    (hm : forall w : List Bool, m (fET w) <= pe B w.length) (hmx : forall x : List Bool, m x <= pe B x.length) :
    CompF T (findS G m) := by
  have cx0 : CompF T (fun z => enc z []) := Found.Owf274.cf_cons2 T _ _ (Found.Owf219.cf_id T) (Found.Owf222.cf_nil T)
  have cI := Found.Owf229.cf_iterG T T (sstep G m) (fun z => enc z []) (fun z => tr (m z)) m
    (cf_sstep G m hp hG cm B hm) cx0 cm (fun _ _ => rfl) (.add (.add .x .x) (.add (.c 2) B)) (fun z _ i hi => by
      refine ⟨True.intro, ?_⟩
      have ⟨w, hw, hl⟩ := iter_form G m z i []
      rw [hw, Found.Owf140.enc_len]
      show z.length + z.length + 2 + ([] ++ w).length <= z.length + z.length + (2 + pe B z.length)
      rw [Nat.add_assoc (z.length + z.length) 2]
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq hl) (Nat.le_trans (Nat.le_of_lt hi) (hmx z))) 2) _)
  exact cf_comp T T _ sET cI cf_sET (fun _ _ => True.intro)

end

end Found.Pnp3254

#print axioms Found.Pnp3254.add_cancel0
#print axioms Found.Pnp3254.nil_of_len0
#print axioms Found.Pnp3254.sstep_enc
#print axioms Found.Pnp3254.iter_form
#print axioms Found.Pnp3254.step_ok
#print axioms Found.Pnp3254.iter_ok
#print axioms Found.Pnp3254.final_ok
#print axioms Found.Pnp3254.find_ok
#print axioms Found.Pnp3254.cf_sstep
#print axioms Found.Pnp3254.cf_find
