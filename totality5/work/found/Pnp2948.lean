/-
  T330 piece 2948. found/Pnp2948 -- cell 3, step C3-7 (s2c-4): variable restriction on formula codes is
  polynomial-time computable.
  The input is enc a (enc (tr k) c): restriction bits a, threshold k and a formula code c. The start state x0 is the
  seven-field state of control af with rest c and empty output (x0_eq), and the run length is |c|. Every state on the
  run has the seven-field shape and length at most 18 |z| + 26 (traj, from the field bounds of Pnp2947 and
  st_len). So by Owf229.cf_iterG the whole run is CompF, and so is its output field txO (cf_txO). Its value is the
  transducer output tx k a af c (txO_val), and on the code of a formula f it is the code of the restricted formula
  rs k a f of LibAccRestrict (txO_rs).
    * IsT, x0, x0_eq, jf, jl, cf_x0, cf_jf, ad2, st_len, BS, st_bound, sz_parts, traj, cf_runT, txO, cf_txO, txO_val,
      txO_rs.
  CIC dependence: none.
-/
import found.Pnp2947
import found.Pnp2447
namespace Found.Pnp2948
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf221 (cf_snd)
open Found.Pnp271 (cf_const)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2943 (St tx)
open Found.Pnp2945
open Found.Pnp2946
open Found.Pnp2947

/-- the inputs: restriction bits, threshold and a code. -/
def IsT (z : List Bool) : Prop := Exists fun a => Exists fun k : Nat => Exists fun c => z = enc a (enc (tr k) c)

def x0 (z : List Bool) : List Bool := mkT [] [] [] (fE (sE z)) (fE z) (sE (sE z)) []

theorem x0_eq (a c : List Bool) (k : Nat) : x0 (enc a (enc (tr k) c)) = encT k a .af c [] := by
  show mkT [] [] [] (fE (sE (enc a (enc (tr k) c)))) (fE (enc a (enc (tr k) c))) (sE (sE (enc a (enc (tr k) c)))) [] = _
  rw [fE_enc, sE_enc, fE_enc, sE_enc]
  rfl

def jl (z : List Bool) : Nat := (sE (sE z)).length

def jf (z : List Bool) : List Bool := tr (jl z)

theorem t_E (z : List Bool) (h : IsT z) : IsE z := by
  have ⟨a, k, c, e⟩ := h
  exact ⟨_, _, e⟩

theorem t_E2 (z : List Bool) (h : IsT z) : IsE2 z := by
  have ⟨a, k, c, e⟩ := h
  exact ⟨_, _, _, e⟩

theorem cf_ss : CompF IsT (fun z => sE (sE z)) := cf_comp IsT IsE sE sE (cf_mono IsE IsT sE cf_drop t_E) cf_drop (fun z h => by
  have ⟨a, k, c, e⟩ := h
  rw [e, sE_enc]
  exact ⟨_, _, rfl⟩)

theorem cf_x0 : CompF IsT x0 :=
  cf_mkT _ _ _ _ _ _ _ (cf_const IsT []) (cf_const IsT []) (cf_const IsT []) (cf_mono IsE2 IsT _ cf_snd t_E2)
    (cf_mono IsE IsT fE cf_fst t_E) cf_ss (cf_const IsT [])

theorem cf_jf : CompF IsT jf := cf_lenOf IsT _ cf_ss

theorem ad2 (x y R S : Nat) (h : x <= y) (h2 : R <= S) : x + x + 2 + R <= y + y + 2 + S :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h h) 2) h2

theorem st_len (t j m kk a r o : List Bool) : (mkT t j m kk a r o).length =
    t.length + t.length + 2 + (j.length + j.length + 2 + (m.length + m.length + 2 + (kk.length + kk.length + 2 +
      (a.length + a.length + 2 + (r.length + r.length + 2 + (o.length + o.length + 2 + 0)))))) := by
  show (enc t (enc j (enc m (enc kk (enc a (enc r (enc o []))))))).length = _
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
    Found.Owf140.enc_len, Found.Owf140.enc_len]
  rfl

def BS : PE := .add (.mul (.c 18) .x) (.c 26)

theorem ar18 (n : Nat) : 6 + 6 + 2 + (n + n + 2 + (n + n + 2 + (n + n + 2 + (n + n + 2 + (n + n + 2 + (4 * n + 4 * n + 2 + 0))))))
    = 18 * n + 26 := by lib_nat

theorem st_bound (n t j m kk a r o : Nat) (ht : t <= 6) (hj : j <= n) (hm : m <= n) (hk : kk <= n) (ha : a <= n)
    (hr : r <= n) (ho : o <= 4 * n) :
    t + t + 2 + (j + j + 2 + (m + m + 2 + (kk + kk + 2 + (a + a + 2 + (r + r + 2 + (o + o + 2 + 0)))))) <= 18 * n + 26 :=
  Nat.le_trans (ad2 _ _ _ _ ht (ad2 _ _ _ _ hj (ad2 _ _ _ _ hm (ad2 _ _ _ _ hk (ad2 _ _ _ _ ha (ad2 _ _ _ _ hr
    (ad2 _ _ _ _ ho (Nat.le_refl 0)))))))) (Nat.le_of_eq (ar18 n))

theorem sz_eq (A K C : Nat) : A + A + 2 + (K + K + 2 + C) = A + (A + 2 + (K + K + 2 + C)) := by lib_nat
theorem sz_eqK (A K C : Nat) : A + A + 2 + (K + K + 2 + C) = K + (A + A + 2 + (K + 2 + C)) := by lib_nat
theorem sz_eqC (A K C : Nat) : A + A + 2 + (K + K + 2 + C) = C + (A + A + 2 + (K + K + 2)) := by lib_nat

theorem sz_parts (a c : List Bool) (k : Nat) :
    a.length <= (enc a (enc (tr k) c)).length /\ k <= (enc a (enc (tr k) c)).length /\ c.length <= (enc a (enc (tr k) c)).length := by
  have hz : (enc a (enc (tr k) c)).length = a.length + a.length + 2 + (k + k + 2 + c.length) := by
    rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len]
  rw [hz]
  exact ⟨Found.Pnp2446.le_of_add _ _ _ (sz_eq _ _ _).symm, Found.Pnp2446.le_of_add _ _ _ (sz_eqK _ _ _).symm,
    Found.Pnp2446.le_of_add _ _ _ (sz_eqC _ _ _).symm⟩

theorem traj (z : List Bool) (hz : IsT z) (i : Nat) (_hi : i < jl z) :
    ET (iterL gT i (x0 z)) /\ (iterL gT i (x0 z)).length <= pe BS z.length := by
  have ⟨a, k, c, e⟩ := hz
  rw [e, x0_eq, run_gT]
  refine ⟨⟨_, _, _, _, _, _, _, rfl⟩, ?_⟩
  have ⟨ha, hk, hc⟩ := sz_parts a c k
  have htk : (tk i c).length <= (enc a (enc (tr k) c)).length := Nat.le_trans (tk_len i c) hc
  show (mkT _ _ _ _ _ _ _).length <= 18 * (enc a (enc (tr k) c)).length + 26
  rw [st_len, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
  refine st_bound _ _ _ _ _ _ _ _ (tg_le _) ?_ ?_ hk ha (Nat.le_trans (dp_len i c) hc) ?_
  · exact Nat.le_trans (jj_fin k (tk i c) .af) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) htk)
  · exact Nat.le_trans (mm_fin k (tk i c) .af (Nat.zero_le k)) hk
  · exact Nat.le_trans (tx_len k a (tk i c) .af) (Nat.mul_le_mul_left 4 htk)

theorem cf_runT : CompF IsT (fun z => iterL gT (jl z) (x0 z)) :=
  Found.Owf229.cf_iterG IsT ET gT x0 jf jl cf_gT cf_x0 cf_jf (fun _ _ => rfl) BS traj

/-- the restricted code, read from the end of the run. -/
def txO (z : List Bool) : List Bool := p6 (iterL gT (jl z) (x0 z))

theorem run_val (a c : List Bool) (k : Nat) :
    iterL gT (jl (enc a (enc (tr k) c))) (x0 (enc a (enc (tr k) c))) = encT k a (fin k .af c) [] (tx k a .af c) := by
  have hj : jl (enc a (enc (tr k) c)) = c.length := by
    show (sE (sE (enc a (enc (tr k) c)))).length = _
    rw [sE_enc, sE_enc]
  rw [hj, x0_eq, run_full]

theorem cf_txO : CompF IsT txO := cf_comp IsT ET _ p6 cf_runT cp6 (fun z h => by
  have ⟨a, k, c, e⟩ := h
  rw [e, run_val]
  exact ⟨_, _, _, _, _, _, _, rfl⟩)

/-- **The value: the transducer output.** -/
theorem txO_val (a c : List Bool) (k : Nat) : txO (enc a (enc (tr k) c)) = tx k a .af c := by
  show p6 (iterL gT (jl (enc a (enc (tr k) c))) (x0 (enc a (enc (tr k) c)))) = _
  rw [run_val]
  exact (pj7 _ _ _ _ _ _ _).2.2.2.2.2.2

/-- **On a formula code: the code of the restricted formula.** -/
theorem txO_rs (a : List Bool) (k : Nat) (f : Found.Pnp815.AF) :
    txO (enc a (enc (tr k) (Found.Pnp821.encA f []))) = Found.Pnp821.encA (LibAccRestrict.rs k a f) [] := by
  rw [txO_val]
  exact Found.Pnp2943.tx_rs k a f

end Found.Pnp2948

#print axioms Found.Pnp2948.x0_eq
#print axioms Found.Pnp2948.t_E
#print axioms Found.Pnp2948.t_E2
#print axioms Found.Pnp2948.cf_ss
#print axioms Found.Pnp2948.cf_x0
#print axioms Found.Pnp2948.cf_jf
#print axioms Found.Pnp2948.ad2
#print axioms Found.Pnp2948.st_len
#print axioms Found.Pnp2948.ar18
#print axioms Found.Pnp2948.st_bound
#print axioms Found.Pnp2948.sz_eq
#print axioms Found.Pnp2948.sz_eqK
#print axioms Found.Pnp2948.sz_eqC
#print axioms Found.Pnp2948.sz_parts
#print axioms Found.Pnp2948.traj
#print axioms Found.Pnp2948.cf_runT
#print axioms Found.Pnp2948.run_val
#print axioms Found.Pnp2948.cf_txO
#print axioms Found.Pnp2948.txO_val
#print axioms Found.Pnp2948.txO_rs
