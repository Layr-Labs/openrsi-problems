FROM python:3.12.11-bookworm@sha256:13c9584604a99ca134c4f41800f74ffc64ee6ac8cf555cf1e704a6087fc84f12 AS prepared
ENV PATH=/opt/lean/bin:/usr/local/bin:/usr/local/sbin:/usr/sbin:/usr/bin:/sbin:/bin
ENV LEAN_PREFIX=/opt/lean PYTHONDONTWRITEBYTECODE=1 MATHLIB_NO_CACHE_ON_UPDATE=1
COPY .openrsi-downloads/ /opt/openrsi-downloads/
COPY dependency-lock.json mathlib-cache.json.gz upstream.lock.json prepare_dependencies.py /opt/dependency-recipe/
COPY upstream/lake-manifest.json /opt/dependency-recipe/upstream-lake-manifest.json
RUN ["python3", "/opt/dependency-recipe/prepare_dependencies.py"]
RUN ["python3", "-c", "import platform,subprocess,sys; assert sys.version_info[:3] == (3,12,11); assert platform.machine() == 'x86_64'; v=subprocess.check_output(['lean','--version'],text=True); assert v.startswith('Lean (version 4.35.0,'),v; print(v); [subprocess.run([x,'--version'],check=True) for x in ('lake','gcc','make','git','ld')]; subprocess.run(['gcc','-x','c','-','-o','/tmp/toolchain-probe'],input=b'#include <stdint.h>\\nint main(void){return sizeof(uint64_t)!=8;}\\n',check=True); subprocess.run(['/tmp/toolchain-probe'],check=True)"]
COPY upstream/ /opt/commit-golf-upstream/
COPY lean_wrapper/LICENSE lean_wrapper/Targets.lean lean_wrapper/Verify.lean lean_wrapper/FastCheck.lean lean_wrapper/lakefile.toml lean_wrapper/lean-toolchain /opt/dependency-recipe/lean_wrapper/
COPY prepare_libraries.py /opt/dependency-recipe/
RUN ["python3", "/opt/dependency-recipe/prepare_libraries.py"]
RUN ["du", "-sk", "/opt/lean", "/opt/commit-golf-dependencies", "/opt/commit-golf-template", "/opt/commit-golf-upstream"]
COPY environment.json /opt/commit-golf-dependencies/environment.json
COPY check_fast.py contract.py envelope.py score.py selftest_wrapper.py environment.json /opt/commit-golf/
COPY verifier/ /opt/commit-golf/verifier/
RUN ["python3", "/opt/commit-golf/selftest_wrapper.py"]
RUN ["python3", "-c", "import json; from pathlib import Path; assert not Path('/opt/openrsi-downloads').exists(); assert not Path('/opt/commit-golf-dependencies/sources/Sail').exists(); assert Path('/opt/commit-golf-template/lean-path.json').is_file(); assert Path('/usr/local/bin/commit-golf-fastcheck').is_file(); assert Path('/opt/commit-golf/check_fast.py').is_file(); p=Path('/opt/commit-golf-dependencies'); a=json.loads((p/'environment.json').read_text()); b=json.loads((p/'dependency-lock.json').read_text()); assert a['dependencies'] == b['dependencies'], 'environment dependency declarations differ from dependency-lock.json'"]
