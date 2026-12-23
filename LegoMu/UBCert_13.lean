module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_13 : checkGFRangeFast 936 1008 = true := by decide +kernel
lemma gp_shard_13 : checkGPRangeFast 884 952 = true := by decide +kernel

end LegoMu.UBCert
