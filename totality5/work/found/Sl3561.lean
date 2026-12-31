/-
  T330 generated piece Sl3561 (gen_seedless.py from found/Pnp3561, seedless count of Pnp3613/Pnp3614). found/Sl3561 -- H67 route (i), step 8f-5b-4i: the whole prefix search as one program.
  On the inputs enc QQ (enc (tr L) []) the map srchF runs L steps of the search step stS of Pnp3560 from the empty
  prefix. Every step keeps the length of the search state (len_iter), so the whole run stays within |z| + 2 bits
  (traj_len), and under NP_RM in P_RM (a theorem hypothesis, never an axiom) srchF is computed on these inputs (cf_srchF).
  With QQ the head of the honest PrefL inputs it returns the search result srch (Pq n L f ps) L [] (srchF_val).
    * lenS, len_iter, traj_len, InS, x0S, jlS, srchF, cf_x0S, cf_srchF, srchF_val.
  CIC dependence: none.
-/
import found.Sl3560
import found.Pnp1537
import found.Owf229
import found.Pnp3614
namespace Found.Sl3561
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Sl3560 (sS stS stS_val hQ)
open Found.Owf140 (enc_len)

theorem lenS (u : List Bool) (r : Nat) (QQ : List Bool) :
    (sS u r QQ).length = (u.length + r) + (u.length + r) + QQ.length + QQ.length + 6 := by
  unfold sS
  rw [enc_len, enc_len, enc_len, tr_len]
  show u.length + u.length + 2 + (r + r + 2 + (QQ.length + QQ.length + 2 + 0)) = _
  lib_nat

/-- **a step keeps the length of the state.** -/
theorem len_iter (QQ : List Bool) : forall (i : Nat) (u : List Bool) (r : Nat),
    (iterL stS i (sS u (r + i) QQ)).length = (sS u (r + i) QQ).length
  | 0, _, _ => rfl
  | i + 1, u, r => by
    show (iterL stS i (stS (sS u ((r + i) + 1) QQ))).length = (sS u ((r + i) + 1) QQ).length
    rw [stS_val, len_iter QQ i _ r, lenS, lenS, Found.Pnp1852.len_snoc]
    lib_nat

theorem traj_len (QQ : List Bool) (L i : Nat) (hi : i < L) :
    (iterL stS i (sS [] L QQ)).length = (sS [] L QQ).length := by
  have e : L = (L - i) + i := (Nat.add_comm i (L - i)).symm.trans (Found.Pnp1537.add_sub_le i L (Nat.le_of_lt hi)) |>.symm
  have h := len_iter QQ i [] (L - i)
  rw [<- e] at h
  exact h

/-- the inputs of the search program. -/
def InS (z : List Bool) : Prop := Exists fun QQ : List Bool => Exists fun L : Nat => z = enc QQ (enc (tr L) [])

def x0S (z : List Bool) : List Bool := enc [] (enc (fET (sET z)) (enc (fET z) []))
def jlS (z : List Bool) : Nat := (fET (sET z)).length

/-- **the whole search.** -/
def srchF (z : List Bool) : List Bool := iterL stS (jlS z) (x0S z)

theorem cf_x0S : CompF Found.Pnp267.T x0S :=
  cf_cons2 _ _ _ (Found.Pnp271.cf_const _ []) (cf_cons2 _ _ _ (Found.Pnp3127.cf_c sET fET cf_sET cf_fET)
    (cf_cons2 _ _ _ cf_fET (Found.Owf222.cf_nil Found.Pnp267.T)))

theorem x0S_val (QQ : List Bool) (L : Nat) : x0S (enc QQ (enc (tr L) [])) = sS [] L QQ := by
  unfold x0S sS
  rw [sET_enc, fET_enc, fET_enc]

theorem jlS_val (QQ : List Bool) (L : Nat) : jlS (enc QQ (enc (tr L) [])) = L := by
  unfold jlS
  rw [sET_enc, fET_enc, tr_len]

/-- **under NP_RM in P_RM the search is one program on its inputs.** -/
theorem cf_srchF (hp : Found.Pnp3035.NPinP) : CompF InS srchF :=
  Found.Owf229.cf_iterG InS Found.Pnp267.T stS x0S (fun z => fET (sET z)) jlS (Found.Sl3560.cf_stS hp)
    (cf_mono _ _ _ cf_x0S (fun _ _ => True.intro))
    (cf_mono _ _ _ (Found.Pnp3127.cf_c sET fET cf_sET cf_fET) (fun _ _ => True.intro))
    (fun z hz => by
      have ⟨QQ, L, e⟩ := hz
      rw [e]
      show fET (sET (enc QQ (enc (tr L) []))) = tr (jlS (enc QQ (enc (tr L) [])))
      rw [jlS_val, sET_enc, fET_enc])
    (.add .x (.c 2))
    (fun z hz i hi => by
      have ⟨QQ, L, e⟩ := hz
      refine ⟨True.intro, ?_⟩
      rw [e] at hi
      rw [jlS_val] at hi
      rw [e, x0S_val, traj_len QQ L i hi, lenS]
      show (0 + L) + (0 + L) + QQ.length + QQ.length + 6 <= (enc QQ (enc (tr L) [])).length + 2
      rw [enc_len, enc_len, tr_len]
      show (0 + L) + (0 + L) + QQ.length + QQ.length + 6 <= QQ.length + QQ.length + 2 + (L + L + 2 + 0) + 2
      have q : QQ.length + QQ.length + 2 + (L + L + 2 + 0) + 2 = (0 + L) + (0 + L) + QQ.length + QQ.length + 6 := by lib_nat
      rw [q]
      exact Nat.le_refl _)

/-- **its value on the honest head.** -/
theorem srchF_val (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) :
    srchF (enc (hQ n L f ps) (enc (tr L) [])) =
      sS (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L []) 0 (hQ n L f ps) := by
  unfold srchF
  rw [jlS_val, x0S_val]
  exact Found.Sl3560.srch_run n L f ps

end Found.Sl3561

#print axioms Found.Sl3561.lenS
#print axioms Found.Sl3561.len_iter
#print axioms Found.Sl3561.traj_len
#print axioms Found.Sl3561.cf_x0S
#print axioms Found.Sl3561.x0S_val
#print axioms Found.Sl3561.jlS_val
#print axioms Found.Sl3561.cf_srchF
#print axioms Found.Sl3561.srchF_val
