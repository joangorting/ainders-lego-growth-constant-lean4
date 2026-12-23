module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_14 : checkGFRangeFast 1008 1080 = true := by decide +kernel
lemma gp_shard_14 : checkGPRangeFast 952 1020 = true := by decide +kernel

end LegoMu.UBCert
