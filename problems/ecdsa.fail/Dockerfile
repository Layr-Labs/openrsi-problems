# Wrap the already reproducibly built evaluator without recompiling its trusted binary.
ARG TRUSTED_IMAGE=openrsi-guest-evaluator:dev
FROM ${TRUSTED_IMAGE}
COPY build.sh score.py /opt/problem/
COPY research/ /opt/problem/
RUN python3 --version && mv /opt/evaluator /opt/build-source && ln -s /output /opt/evaluator \
    && useradd --no-create-home --shell /usr/sbin/nologin --uid 10002 candidate \
    && chmod -R a+rX /opt/problem
ENV EVALUATOR_ROOT=/opt/build-source
WORKDIR /work
