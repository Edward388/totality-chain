/-
  T330 piece 2959. found/Pnp2959 -- cell 3, step C3-7 (s2e-5): the capped restriction on formula codes is
  polynomial-time computable.
  The input is enc (tr n) (enc a (enc (tr k) c)): cap n, restriction bits a, threshold k and a formula code c. The start
  state x03 is the eight-field state of control af with rest c and empty output (x03_eq), and the run length is |c|.
  Every state on the run has the eight-field shape and length at most 22 |z| + 32 (traj3, from the field bounds of
  Pnp2958 and st8_len). So by Owf229.cf_iterG the run is CompF, and so is its output field txO3 (cf_txO3). Its value is
  tx3 n k a af c (txO3_val), and on the code of a formula f it is the code of tr n (rs k a f) (txO3_rt).
    * IsT3, x03, x03_eq, jl3, jf3, cf_s1..cf_s3, cf_x03, cf_jf3, st8_len, BS3, ar22, st8_bound, sz4, sz_parts3, traj3,
      cf_runT3, txO3, run_val3, cf_txO3, txO3_val, txO3_rt.
  CIC dependence: none.
-/
import found.Pnp2958
import found.Pnp2948
namespace Found.Pnp2959
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Pnp271 (cf_const)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2947 (tk_len dp_len)
open Found.Pnp2948 (ad2)
open Found.Pnp2955 (St3 tx3)
open Found.Pnp2956
open Found.Pnp2957 (ET8 cf_gT3 cf_mk8 cq7)
open Found.Pnp2958

/-- the inputs: cap, restriction bits, threshold and a code. -/
def IsT3 (z : List Bool) : Prop :=
  Exists fun n : Nat => Exists fun a => Exists fun k : Nat => Exists fun c => z = enc (tr n) (enc a (enc (tr k) c))

def x03 (z : List Bool) : List Bool := mk8 [] [] [] (fE z) (fE (sE (sE z))) (fE (sE z)) (sE (sE (sE z))) []

theorem x03_eq (n k : Nat) (a c : List Bool) : x03 (enc (tr n) (enc a (enc (tr k) c))) = encT3 n k a .af c [] := by
  show mk8 [] [] [] (fE (enc (tr n) (enc a (enc (tr k) c)))) (fE (sE (sE (enc (tr n) (enc a (enc (tr k) c))))))
    (fE (sE (enc (tr n) (enc a (enc (tr k) c))))) (sE (sE (sE (enc (tr n) (enc a (enc (tr k) c)))))) [] = _
  rw [fE_enc, sE_enc, sE_enc, fE_enc, sE_enc, fE_enc]
  rfl

def jl3 (z : List Bool) : Nat := (sE (sE (sE z))).length

def jf3 (z : List Bool) : List Bool := tr (jl3 z)

theorem t3_E (z : List Bool) (h : IsT3 z) : IsE z := by
  have ⟨n, a, k, c, e⟩ := h
  exact ⟨_, _, e⟩

theorem cf_s1 : CompF IsT3 (fun z => sE z) := cf_mono IsE IsT3 sE cf_drop t3_E

theorem cf_s2 : CompF IsT3 (fun z => sE (sE z)) := cf_comp IsT3 IsE sE sE cf_s1 cf_drop (fun z h => by
  have ⟨n, a, k, c, e⟩ := h
  rw [e, sE_enc]
  exact ⟨_, _, rfl⟩)

theorem cf_s3 : CompF IsT3 (fun z => sE (sE (sE z))) := cf_comp IsT3 IsE (fun z => sE (sE z)) sE cf_s2 cf_drop (fun z h => by
  have ⟨n, a, k, c, e⟩ := h
  rw [e, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩)

theorem cf_f1 : CompF IsT3 (fun z => fE (sE z)) := cf_comp IsT3 IsE sE fE cf_s1 cf_fst (fun z h => by
  have ⟨n, a, k, c, e⟩ := h
  rw [e, sE_enc]
  exact ⟨_, _, rfl⟩)

theorem cf_f2 : CompF IsT3 (fun z => fE (sE (sE z))) := cf_comp IsT3 IsE (fun z => sE (sE z)) fE cf_s2 cf_fst (fun z h => by
  have ⟨n, a, k, c, e⟩ := h
  rw [e, sE_enc, sE_enc]
  exact ⟨_, _, rfl⟩)

theorem cf_x03 : CompF IsT3 x03 :=
  cf_mk8 _ _ _ _ _ _ _ _ (cf_const IsT3 []) (cf_const IsT3 []) (cf_const IsT3 []) (cf_mono IsE IsT3 fE cf_fst t3_E)
    cf_f2 cf_f1 cf_s3 (cf_const IsT3 [])

theorem cf_jf3 : CompF IsT3 jf3 := cf_lenOf IsT3 _ cf_s3

theorem st8_len (t j m nn kk a r o : List Bool) : (mk8 t j m nn kk a r o).length =
    t.length + t.length + 2 + (j.length + j.length + 2 + (m.length + m.length + 2 + (nn.length + nn.length + 2 +
      (kk.length + kk.length + 2 + (a.length + a.length + 2 + (r.length + r.length + 2 + (o.length + o.length + 2 + 0))))))) := by
  show (enc t (enc j (enc m (enc nn (enc kk (enc a (enc r (enc o [])))))))).length = _
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len,
    Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len]
  rfl

def BS3 : PE := .add (.mul (.c 22) .x) (.c 32)

theorem ar22 (n : Nat) : 8 + 8 + 2 + (n + n + 2 + ((n + n) + (n + n) + 2 + (n + n + 2 + (n + n + 2 + (n + n + 2 + (n + n + 2 + (4 * n + 4 * n + 2 + 0))))))) = 22 * n + 32 := by lib_nat

theorem st8_bound (N t j m nn kk a r o : Nat) (ht : t <= 8) (hj : j <= N) (hm : m <= N + N) (hn : nn <= N)
    (hk : kk <= N) (ha : a <= N) (hr : r <= N) (ho : o <= 4 * N) :
    t + t + 2 + (j + j + 2 + (m + m + 2 + (nn + nn + 2 + (kk + kk + 2 + (a + a + 2 + (r + r + 2 + (o + o + 2 + 0))))))) <=
      22 * N + 32 :=
  Nat.le_trans (ad2 _ _ _ _ ht (ad2 _ _ _ _ hj (ad2 _ _ _ _ hm (ad2 _ _ _ _ hn (ad2 _ _ _ _ hk (ad2 _ _ _ _ ha
    (ad2 _ _ _ _ hr (ad2 _ _ _ _ ho (Nat.le_refl 0))))))))) (Nat.le_of_eq (ar22 N))

theorem sz4 (N A K C : Nat) : N + N + 2 + (A + A + 2 + (K + K + 2 + C)) = N + (N + 2 + (A + A + 2 + (K + K + 2 + C))) /\
    N + N + 2 + (A + A + 2 + (K + K + 2 + C)) = A + (N + N + 2 + (A + 2 + (K + K + 2 + C))) /\
    N + N + 2 + (A + A + 2 + (K + K + 2 + C)) = K + (N + N + 2 + (A + A + 2 + (K + 2 + C))) /\
    N + N + 2 + (A + A + 2 + (K + K + 2 + C)) = C + (N + N + 2 + (A + A + 2 + (K + K + 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> lib_nat

theorem sz_parts3 (n k : Nat) (a c : List Bool) :
    n <= (enc (tr n) (enc a (enc (tr k) c))).length /\ a.length <= (enc (tr n) (enc a (enc (tr k) c))).length /\
    k <= (enc (tr n) (enc a (enc (tr k) c))).length /\ c.length <= (enc (tr n) (enc a (enc (tr k) c))).length := by
  have hz : (enc (tr n) (enc a (enc (tr k) c))).length = n + n + 2 + (a.length + a.length + 2 + (k + k + 2 + c.length)) := by
    rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
  rw [hz]
  have h4 := sz4 n a.length k c.length
  exact ⟨Found.Pnp2446.le_of_add _ _ _ h4.1.symm, Found.Pnp2446.le_of_add _ _ _ h4.2.1.symm,
    Found.Pnp2446.le_of_add _ _ _ h4.2.2.1.symm, Found.Pnp2446.le_of_add _ _ _ h4.2.2.2.symm⟩

theorem traj3 (z : List Bool) (hz : IsT3 z) (i : Nat) (_hi : i < jl3 z) :
    ET8 (iterL gT3 i (x03 z)) /\ (iterL gT3 i (x03 z)).length <= pe BS3 z.length := by
  have ⟨n, a, k, c, e⟩ := hz
  rw [e, x03_eq, run_gT3]
  refine ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, ?_⟩
  have ⟨hn, ha, hk, hc⟩ := sz_parts3 n k a c
  have htk : (tk i c).length <= (enc (tr n) (enc a (enc (tr k) c))).length := Nat.le_trans (tk_len i c) hc
  show (mk8 _ _ _ _ _ _ _ _).length <= 22 * (enc (tr n) (enc a (enc (tr k) c))).length + 32
  rw [st8_len, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len]
  refine st8_bound _ _ _ _ _ _ _ _ _ (tg3_le _) ?_ ?_ hn hk ha (Nat.le_trans (dp_len i c) hc) ?_
  · exact Nat.le_trans (jj3_fin n k (tk i c) .af) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) htk)
  · exact Nat.le_trans (mm3_fin n k (tk i c) .af (Nat.zero_le _)) (Nat.add_le_add hn hk)
  · exact Nat.le_trans (tx3_len n k a (tk i c) .af) (Nat.mul_le_mul_left 4 htk)

theorem cf_runT3 : CompF IsT3 (fun z => iterL gT3 (jl3 z) (x03 z)) :=
  Found.Owf229.cf_iterG IsT3 ET8 gT3 x03 jf3 jl3 cf_gT3 cf_x03 cf_jf3 (fun _ _ => rfl) BS3 traj3

/-- the capped restricted code, read from the end of the run. -/
def txO3 (z : List Bool) : List Bool := q7 (iterL gT3 (jl3 z) (x03 z))

theorem run_val3 (n k : Nat) (a c : List Bool) :
    iterL gT3 (jl3 (enc (tr n) (enc a (enc (tr k) c)))) (x03 (enc (tr n) (enc a (enc (tr k) c)))) =
      encT3 n k a (fin3 n k .af c) [] (tx3 n k a .af c) := by
  have hj : jl3 (enc (tr n) (enc a (enc (tr k) c))) = c.length := by
    show (sE (sE (sE (enc (tr n) (enc a (enc (tr k) c)))))).length = _
    rw [sE_enc, sE_enc, sE_enc]
  rw [hj, x03_eq, run_full3]

theorem cf_txO3 : CompF IsT3 txO3 := cf_comp IsT3 ET8 _ q7 cf_runT3 cq7 (fun z h => by
  have ⟨n, a, k, c, e⟩ := h
  rw [e, run_val3]
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩)

/-- **The value: the transducer output.** -/
theorem txO3_val (n k : Nat) (a c : List Bool) : txO3 (enc (tr n) (enc a (enc (tr k) c))) = tx3 n k a .af c := by
  show q7 (iterL gT3 (jl3 (enc (tr n) (enc a (enc (tr k) c)))) (x03 (enc (tr n) (enc a (enc (tr k) c))))) = _
  rw [run_val3]
  exact (pj8 _ _ _ _ _ _ _ _).2.2.2.2.2.2.2

/-- **On a formula code: the code of the capped restricted formula.** -/
theorem txO3_rt (n k : Nat) (a : List Bool) (f : Found.Pnp815.AF) :
    txO3 (enc (tr n) (enc a (enc (tr k) (Found.Pnp821.encA f [])))) =
      Found.Pnp821.encA (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) [] := by
  rw [txO3_val]
  exact Found.Pnp2955.tx3_rt n k a f

end Found.Pnp2959

#print axioms Found.Pnp2959.x03_eq
#print axioms Found.Pnp2959.t3_E
#print axioms Found.Pnp2959.cf_s1
#print axioms Found.Pnp2959.cf_s2
#print axioms Found.Pnp2959.cf_s3
#print axioms Found.Pnp2959.cf_f1
#print axioms Found.Pnp2959.cf_f2
#print axioms Found.Pnp2959.cf_x03
#print axioms Found.Pnp2959.cf_jf3
#print axioms Found.Pnp2959.st8_len
#print axioms Found.Pnp2959.ar22
#print axioms Found.Pnp2959.st8_bound
#print axioms Found.Pnp2959.sz4
#print axioms Found.Pnp2959.sz_parts3
#print axioms Found.Pnp2959.traj3
#print axioms Found.Pnp2959.cf_runT3
#print axioms Found.Pnp2959.run_val3
#print axioms Found.Pnp2959.cf_txO3
#print axioms Found.Pnp2959.txO3_val
#print axioms Found.Pnp2959.txO3_rt
