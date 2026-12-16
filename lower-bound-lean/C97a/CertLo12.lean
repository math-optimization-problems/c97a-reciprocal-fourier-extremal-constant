module

public import C97a.CertLoCore
import C97a.CertLo10

@[expose] public section

namespace ErdosC97a

lemma loBlock_60 : checkLoBlock4 60 = true := by decide +kernel
lemma loBlock_61 : checkLoBlock4 61 = true := by decide +kernel
lemma loBlock_62 : checkLoBlock4 62 = true := by decide +kernel
lemma loBlock_63 : checkLoBlock4 63 = true := by decide +kernel
lemma loBlock_64 : checkLoBlock4 64 = true := by decide +kernel

end ErdosC97a
